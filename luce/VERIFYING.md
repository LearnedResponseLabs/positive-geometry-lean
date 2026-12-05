# Reproducing the Lean checks

The verifier is an offline Linux program for trusted source and dependency inputs. It does not need the research repository, its orchestration tools, a service manager, or network access during verification. It is not a sandbox for hostile Lean code.

## Dependencies

Use Python 3.11 or later and Lean `leanprover/lean4:v4.33.0-rc1`. Install the exact package revisions in `lean/lake-manifest.json`, including Mathlib `79d0395a1825a6264ad5d269e35e60537518955e`. The verifier expects prebuilt package objects and does not build or modify that dependency cache.

The checking tools are separate dependencies:

| Tool | Upstream | Revision |
|---|---|---|
| Comparator | https://github.com/leanprover/comparator | `c3903e1ed0148a32cd39510707c632dc4d265514` |
| lean4export | https://github.com/leanprover/lean4export | `af5aa64bb914c3c2c781f378088dbd38acf4f804` |
| nanoda_lib 0.4.19 | https://github.com/ammkrn/nanoda_lib | `3a2407216ee84a75f9e1aead6803d0578be06ae7` |

Prepare dependencies in a separate directory. For the Lean packages, copy `lean/lakefile.toml`, `lean/lake-manifest.json` and `lean/lean-toolchain` there; obtain the manifest-specified dependencies and their matching prebuilt objects using Lake/Mathlib's cache workflow. Keep the supplied manifest unchanged. For Comparator and lean4export, check out the revisions above and build their libraries with the same Lean toolchain. Comparator's supplied manifest selects the same lean4export revision. The required object layout is:

```
TOOLS/
  lean4export/.lake/build/lib/lean/
  comparator/.lake/build/lib/lean/
  comparator/.lake/packages/lean4export/.lake/build/lib/lean/
PACKAGES/
  mathlib/.lake/build/lib/lean/
  batteries/.lake/build/lib/lean/
  ... the other manifest dependencies ...
TOOLCHAIN/
  bin/lean
  bin/lake
  bin/nanoda_bin
  lib/lean/
```

Build nanoda with `cargo build --release` at the specified revision, then provide its `target/release/nanoda_bin` at `TOOLCHAIN/bin/nanoda_bin`. The driver imports Comparator's library directly; its command-line executable and landrun are not used. The reported validation used existing dependency objects and binaries, not an independent rebuild of those dependencies. Dependency acquisition/build commands are setup guidance, not an additional tested result.

## Example dependency setup

The following setup uses network access and builds the checking tools separately. It was not rerun as part of the reported offline verification. Start with Lean v4.33.0-rc1 selected, Git and Rust/Cargo installed, and choose fresh absolute directories:

```sh
LUCE_BUNDLE=/absolute/path/to/luce
LUCE_SETUP=/absolute/path/to/fresh-dependencies
LUCE_TOOLS=/absolute/path/to/fresh-checking-tools
mkdir -p "$LUCE_SETUP" "$LUCE_TOOLS"
cp -R "$LUCE_BUNDLE/lean" "$LUCE_SETUP/lean"
cd "$LUCE_SETUP/lean"
lake --locked exe cache get

cd "$LUCE_TOOLS"
git clone https://github.com/leanprover/lean4export.git lean4export
git -C lean4export checkout --detach af5aa64bb914c3c2c781f378088dbd38acf4f804
cd lean4export
lake --locked build Export

cd "$LUCE_TOOLS"
git clone https://github.com/leanprover/comparator.git comparator
git -C comparator checkout --detach c3903e1ed0148a32cd39510707c632dc4d265514
cd comparator
lake --locked build Comparator

cd "$LUCE_TOOLS"
git clone https://github.com/ammkrn/nanoda_lib.git nanoda_lib
git -C nanoda_lib checkout --detach 3a2407216ee84a75f9e1aead6803d0578be06ae7
cd nanoda_lib
cargo build --locked --release
```

Use `LUCE_SETUP/lean/.lake/packages` as the `--packages` path and `LUCE_TOOLS` as `--tools`. Supply the resulting nanoda binary at the toolchain location described above. Check the setup's dependency manifest against the delivered one before verification. If obtaining/building dependencies fails, that is a setup failure, not a result about the Luce proofs.

## Run

From the delivered `luce` directory:

```sh
python3 verify_manifest.py
python3 checks/verify.py \
  --toolchain /path/to/TOOLCHAIN \
  --packages /path/to/PACKAGES \
  --tools /path/to/TOOLS \
  --lock /path/to/shared-lean.lock \
  --run-id check01
```

Choose a lock shared by other Lean jobs on your machine. The runner creates it if absent. Use `--cpu N` to choose one available CPU; otherwise it selects the lowest allowed CPU. Give every attempt a new run ID. Results and a fresh source/build copy go under `checks/out/<run-id>/`. The delivered sources remain unchanged.

The full run resolves the offline Lake environment, freshly compiles every delivered local module, inventories the axioms of all 61 roots, exports and compares all ten groups with the default Lean kernel and nanoda, and runs five refusal controls. The deliberate failures are: a `sorry` proof, a different statement, a missing nanoda executable, a different compared definition, and a shadow TwoPaths target. A compilation error is not a successful refusal control.

A successful process exits zero and writes `RESULT.json` with `status: PASS`; individual logs are in the fresh copy's `checks/out/`. A partial run or `STOP` is not a verification result. Logs include local paths selected by the person running the verifier; inspect them before sharing.

The runner binds itself to one CPU, invokes Lean serially with one Lean worker thread, samples anonymous memory and tasks in each call's process group, checks a 30-minute call deadline and a six-hour deadline at call admission and during calls/lock waits, and kills the call group before releasing the lock. The optional service wrapper provides the hard whole-program deadline, including work between calls. Memory observations are sampled; they are not a hard quota or a security boundary. A process exiting between `/proc` reads can have no remaining memory fields. For an independent hard memory/time backstop on a systemd Linux machine, the optional wrapper is:

```sh
systemd-run --user --wait --pipe --collect \
  -p MemoryMax=10G -p MemorySwapMax=0 -p CPUQuota=100% \
  -p TasksMax=80 -p RuntimeMaxSec=21600 -p TimeoutStopSec=15 \
  -p KillMode=control-group \
  python3 /absolute/path/to/luce/checks/verify.py \
  --toolchain /path/to/TOOLCHAIN --packages /path/to/PACKAGES \
  --tools /path/to/TOOLS --lock /path/to/shared-lean.lock --run-id check02
```

Allow several gigabytes of free disk for objects and exports. No disk quota is enforced by this portable runner. Dependencies and other system activity can affect runtime and memory use.

## What the checks establish

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Challenge modules deliberately contain placeholders. Proof modules must establish the selected challenge statements using only the permitted axioms. The comparison checks the selected definitions and the two kernels check the solution exports.

This verifies the formal statements, including their explicit premises. It does not prove their correspondence to every informal claim, discharge unproved premises, or establish the unformalized results. See `checks/result_mapping.json` and the coverage qualifications in `README.md`.
