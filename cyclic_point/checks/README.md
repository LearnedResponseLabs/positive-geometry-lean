# Checking the formal source

From this directory run `python3 check.py --toolchain TOOLCHAIN --packages PACKAGES --tools COMPARATOR_TOOLS --lock LOCKFILE`. The tool directory contains the prebuilt comparator and lean4export projects. The command builds every needed module, checks every listed axiom inventory and runs all 68 comparisons covering 193 distinct theorem names through both kernels. Use a fresh extraction for each run; output goes to checks/out and lean/.lake. It performs no downloads.

For example, from this directory, with the toolchain installed by Elan and a lock file shared with your other Lean jobs:

```sh
python3 check.py --toolchain ~/.elan/toolchains/leanprover--lean4---v4.33.0-rc1 \
  --packages /path/to/PACKAGES --tools /path/to/TOOLS --lock /path/to/shared-lean.lock
python3 check.py --toolchain ~/.elan/toolchains/leanprover--lean4---v4.33.0-rc1 \
  --packages /path/to/PACKAGES --tools /path/to/TOOLS --lock /path/to/shared-lean.lock --phase controls
```

## Requirements and limits

- **System.** Linux (the checker reads `/proc`), `flock`, Python 3 and Git. Lean `leanprover/lean4:v4.33.0-rc1`, as
  `lean/lean-toolchain` pins it; this toolchain has no bundled Comparator.
- **Disk.** While a Lean call runs, the checker stops with `aggregate resource stop` if the file system holding this
  extraction has less than 100 GB free, or if the files under the extraction add up to more than 50 GB. Start with more
  than 100 GB free.
- **Memory and time.** Each Lean call is stopped after 30 minutes or at 8 GiB of sampled resident memory. The checker's
  process tree is stopped above 9.5 GB in all or above six processes. If `CYCLIC_START_EPOCH` is set (seconds since
  1970), the run also stops ten hours after that time.
- **Pinned tools.** The checker imports the libraries of these tools; their executables are not used.

| Tool | Upstream | Revision | Where `--tools` must hold it |
|---|---|---|---|
| Comparator | https://github.com/leanprover/comparator | `c3903e1ed0148a32cd39510707c632dc4d265514` (tag `v4.33.0-rc1`) | `TOOLS/comparator/.lake/build/lib/lean/` |
| lean4export | https://github.com/leanprover/lean4export | `af5aa64bb914c3c2c781f378088dbd38acf4f804` (tag `v4.33.0-rc1`) | `TOOLS/lean4export/.lake/build/lib/lean/`, and as Comparator's own dependency, which its manifest pins to the same revision, `TOOLS/comparator/.lake/packages/lean4export/.lake/build/lib/lean/` |
| nanoda | https://github.com/ammkrn/nanoda_lib | version 0.4.19 (`3a2407216ee84a75f9e1aead6803d0578be06ae7`) | the executable `TOOLCHAIN/bin/nanoda_bin` |

  Build both Lean libraries with the same toolchain. The Lean packages in `PACKAGES` are those of
  `lean/lake-manifest.json`, at its revisions, with prebuilt objects; the checker compares each package's Git revision
  with the manifest and stops on a difference. `../luce/VERIFYING.md` in this repository gives commands that set up the
  same tools at the same revisions for the same toolchain.
- **Nanoda.** `check.py` sets `NANODA_BIN` itself, to `TOOLCHAIN/bin/nanoda_bin`, for every call (`checks/check.py`,
  lines 55–57); a `NANODA_BIN` already set in the environment is ignored. Put the nanoda executable at that path. Only
  the controls phase changes it, on purpose, to an absent file.

Use the compiler and dependency revisions pinned in `lean/`. Build the solution roots in `checks/inventory.json`, in dependency order; each root is imported by `Release.lean`. Then build `Release.lean` and `verification/Layer7Controls.lean`, the two modules `axioms.lean` imports. Build each challenge root separately. Run `lean axioms.lean` with the compiled local and dependency libraries on `LEAN_PATH`.

For each entry of `comparator.json`, use `verification/ExportDriver.lean` to export its challenge and solution modules with `theorem_names`, `definition_names`, `permitted_axioms` and the primitive names from `verification/CompareExports.lean`. Pass those two export files and that entry as a JSON file to `verification/CompareExports.lean`, with phase `final`. The exporter uses the standalone lean4export library first. For comparisons, put Comparator and its bundled export parser before the standalone exporter on `LEAN_PATH`. The supplied `check.py` sets these two orders explicitly and puts the toolchain bin directory first on PATH itself for every Lean call. It gives the same verdicts with or without `python3 -O`. It runs nanoda from `TOOLCHAIN/bin/nanoda_bin` (see *Nanoda* above). Both acceptance messages and a successful exit are required.

Run the same command with `--phase controls` after `--phase all`. The three defect checks submit a frozen challenge as its own solution, change a weak participation inequality to a strict inequality in a challenge, and point `NANODA_BIN` to an absent executable after a valid default-kernel replay. They must fail for the intended reason.

The checks require installed tooling; no dependencies or executables are downloaded by this archive.
