# Checking the formal source

From this directory run `python3 check.py --toolchain TOOLCHAIN --packages PACKAGES --tools COMPARATOR_TOOLS --lock LOCKFILE`. The tool directory contains the prebuilt comparator and lean4export projects. The command builds every needed module, checks every listed axiom inventory and runs all 68 comparisons covering 193 distinct theorem names through both kernels. Use a fresh extraction for each run; output goes to checks/out and lean/.lake. It performs no downloads.

Use the compiler and dependency revisions pinned in `lean/`. Build the solution roots in `checks/inventory.json`, in dependency order; each root is imported by `Release.lean`. Then build `Release.lean` and `verification/Layer7Controls.lean`, the two modules `axioms.lean` imports. Build each challenge root separately. Run `lean axioms.lean` with the compiled local and dependency libraries on `LEAN_PATH`.

For each entry of `comparator.json`, use `verification/ExportDriver.lean` to export its challenge and solution modules with `theorem_names`, `definition_names`, `permitted_axioms` and the primitive names from `verification/CompareExports.lean`. Pass those two export files and that entry as a JSON file to `verification/CompareExports.lean`, with phase `final`. The exporter uses the standalone lean4export library first. For comparisons, put Comparator and its bundled export parser before the standalone exporter on `LEAN_PATH`. The supplied `check.py` sets these two orders explicitly and puts the toolchain bin directory first on PATH itself for every Lean call. It gives the same verdicts with or without `python3 -O`. Point `NANODA_BIN` to the independent kernel executable. Both acceptance messages and a successful exit are required.

Run the same command with `--phase controls` after `--phase all`. The three defect checks submit a frozen challenge as its own solution, change a weak participation inequality to a strict inequality in a challenge, and point `NANODA_BIN` to an absent executable after a valid default-kernel replay. They must fail for the intended reason.

The checks require installed tooling; no dependencies or executables are downloaded by this archive.
