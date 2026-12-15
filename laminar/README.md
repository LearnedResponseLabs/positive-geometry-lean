# Laminar split tilings: Lean statements and proofs

This folder accompanies *Laminar Split Tilings, Stacked Polytopes and Canonical Forms*. The paper's results are proof
candidates pending external review. Its numbers below are those of the paper as restructured on 14 December 2026; the
Lean files cite the paper by its LaTeX labels (such as `prop:corner`), which did not change. The Lean library gives
definitions and proofs for labelled point configurations, their circuits and orientations, laminar splits and fills,
stackings and stacked boundaries, balanced colourings and their planar sections, canonical forms of simplices, the
barrier and the Fisher gradient flow on a tetrahedron, dual volumes, and the trigonometric values of the cyclically
symmetric point.

There are 262 frozen statements, in 22 comparison configurations. Every one is proved, and each proof uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## What the frozen statements formalize

The statements are written with the library's own definitions (for example `Laminar.Stacking`,
`Laminar.StackedBoundary`, `Laminar.Separable`). Matching them with the paper's statements is a reading of the
definitions against the paper, made by hand; it is not itself machine-checked. Read that way, the frozen statements
state the following results of the paper in full:

| Paper | Main Lean statements | Configuration | What they state |
|---|---|---|---|
| Propositions 4.2 and 4.3 | `Laminar.simplex_fill_iff_stacking`, `Laminar.stacking_iff_stackedBoundary`, `Laminar.fill_eq_stacking`, `Laminar.stacking_card`, `Laminar.stacking_separators`, `Laminar.separatingIn_iff_faces` | `laminar_layer_3`, `laminar_stacked_faces` | for points in general position in `R^k`, `k ≥ 3`: a filling laminar tiling by simplices exists exactly when the points are in convex position with a stacked boundary; the fill is then the stacking triangulation, it is unique, and it has `n - k` simplices; its splits are the faces shared by two simplices of the stacking |
| Proposition 9.4 | `Laminar.positive_sections_five`, `Laminar.positive_sections_six`, `Laminar.positive_sections_large`, `Laminar.positive_section_corners` | `laminar_layer_7` | which balanced colourings of the positive fill have a planar section: all of them for five points, four labelled colourings for six, and for seven or more exactly the colouring whose two-label class is the two endpoints; the corners of that section |
| Proposition 9.5 | `Laminar.corner_plane_iff`, `Laminar.corner_separable_iff`, `Laminar.corner_separable_iff_crossings` | `laminar_layer_6b4` | a separating plane through a point of a mixed hull edge exists exactly when every straddling triple satisfies the same-side condition; a colouring is separable exactly when this holds somewhere on the edge, equivalently when the crossings along the edge are ordered |
| Corollary 9.6 | `Laminar.book_pages_angular`, `Laminar.book_separable_iff_pos`, `Laminar.book_separable_iff_neg`, `Laminar.book_sections_ncard`, `Laminar.book_crossing_mem`, `Laminar.book_crossing_order` | `laminar_layer_6b4` | for a book, the pages have one angular sign, the separability criteria for the two non-spine colourings, the count of separable balanced colourings, and the order of the spine crossings |
| Proposition 10.2 (b) | `Laminar.separable_forall_iff_spineColouring` | `laminar_layer_6b2` | a balanced colouring is separable in every realization of a fill exactly when one colour class is a spine pair |
| Proposition 10.3 | `Laminar.exists_realization_separable_pair_iff`, `Laminar.balanced_xor`, `Laminar.edge_mono_ncard` | `laminar_layer_6b3`, `laminar_layer_5` | two balanced colourings, distinct up to exchange, are separable in one realization exactly when their exclusive or is thin |

They state parts of the following results:

| Paper | Main Lean statements | Configuration | What is covered |
|---|---|---|---|
| Lemma 3.1, Proposition 3.2, Proposition 3.4 (behind Theorem A) | `Laminar.residueFn_on_face`, `Laminar.residueFn_cancel`, `Laminar.signedForm_stellar`, `Laminar.simplexForm_stellar_interior`, `Laminar.hull_inter_eq_of_disjoint_interiors` | `laminar_forms_1`, `laminar_layer_2a` | the residue of a simplex function on a face and the cancellation along a shared face, as scalar identities; stellar additivity of simplex functions; two simplices with disjoint interiors meet in a common face. Differential forms and the positive-geometry statement are not formalized |
| Corollary 4.4 | `Laminar.positive_stacking`, `Laminar.positive_fill`, `Laminar.positive_five_flip` | `laminar_layer_3`, `laminar_forms_1` | positive configurations have the stacking `{0, j+1, j+2, m+3}`, which is their only fill; the flip identity for five positive points |
| Proposition 4.5, Remark 4.6 | `Laminar.stacked_interior_fill_iff`, `Laminar.stacked_interior_fill_tiles`, `Laminar.one_point_fill`, `Laminar.simplex_point_admissible_card`, `Laminar.FrozenFixtures.octa4_fill` | `laminar_layer_4` | with interior points added to a stacked boundary, a fill exists exactly when every occupied simplex has at most `k - 2` facets on the hull, and its tiles are the occupied simplices enlarged by their interior points; the binomial count of admissible splits; the octahedral example |
| Proposition 4.7 | `Laminar.fill_unique`, `Laminar.fill_iff_pieces_terminal`, `Laminar.pieces_tree`, `Laminar.fill_any_first_split`, `Laminar.capping_fill`, `Laminar.frozen_tile_iff` | `laminar_layer_2c`, `laminar_layer_3`, `laminar_layer_4` | fills of any hull are unique and are given by the pieces cut out by the separating simplices; the pieces form a tree; any separator can be split first; the capping criterion and which cores occur as frozen tiles |
| Proposition 4.8 | `Laminar.frozen_iff`, `Laminar.reached_terminal_iff`, `Laminar.supporting_iff`, `Laminar.side_admissible_iff` | `laminar_layer_1`, `laminar_layer_2a` | with supporting inherited facets, a cell of `k + 2` points is frozen exactly when each side of its circuit has at most one label or at least three labels omitted by some inherited facet; the same test for the cells the bisection reaches |
| Remark 4.12 | `Laminar.splitPair_iff`, `Laminar.splitPairs_card`, `Laminar.split_covers_iff`, `Laminar.planar_flip_connected`, `Laminar.delta_exchange` | `laminar_layer_1`, `laminar_layer_8` | for `k + 2` points in general position the hyperplane through all but two labels separates them exactly when their circuit coefficients have the same sign, giving `C(p,2) + C(q,2)` split pairs; the split pairs that cover the cell; planar flips connect all convex planar laminar tilings; the exchange identity |
| Proposition 5.1 | `Laminar.barrier_one_eq_log_simplexForm`, `Laminar.barrier_strictConvexOn`, `Laminar.barrier_min` | `laminar_layer_9` | on a tetrahedron: the unit-weight barrier is the logarithm of the canonical function plus a constant; the weighted barrier is strictly convex, with unique minimiser `Σ_v (w_v / Σ w) v` |
| Lemma 6.1, Proposition 6.2, Corollary 6.3, Remark 6.9 | `Laminar.fisher_gradient`, `Laminar.fisherFlow_solution`, `Laminar.exit_rule`, `Laminar.catchment_eq_hull`, `Laminar.section_share`, `Laminar.avgFiberDensity_area_weights`, `Laminar.areaShares_not_affine`, `Laminar.torusOrbit_tendsto` | `laminar_layer_9`, `laminar_density_1` | on one tetrahedron: the Fisher gradient, the explicit flow and its exit face, the catchment regions and their shares, the fibre density with area weights, the example showing that recomputed area weights are not affine invariant, and the limit of torus orbits |
| Propositions 9.1 and 9.2 | `Laminar.class_two_iff_spine`, `Laminar.levelDisk_homeomorph_closedBall`, `Laminar.section_eq_convexHull_corners`, `Laminar.sectionCorners_ncard`, `Laminar.separable_iff_no_segment_triangle`, `Laminar.planeSection_homeomorph_closedBall` | `laminar_layer_5`, `laminar_layer_6`, `laminar_layer_6b`, `laminar_layer_6c` | the six labelled colour classes and their spines; the level set of a balanced colouring is a disk; a planar section is the convex hull of its `2n - 4` corners, and a colouring is separable exactly when no monochromatic segment meets a triangle of the other colour |
| Remark 9.7 | `Laminar.zigzag_rule_pos`, `Laminar.positive_tiles_inter`, `Laminar.no_spine_rule_five` | `laminar_layer_7` | the sign rule for positive tiles; for six or more points the labels common to all positive tiles are the first and the last; for five points, no equivariant rule picks one edge of the shared triangle |
| Proposition 10.2 (a), (c) | `Laminar.exists_realization_separable`, `Laminar.exists_realization_blocking_iff`, `Laminar.no_three_sections`, `Laminar.gp_path_keeps_block` | `laminar_layer_6b2`, `laminar_layer_6`, `laminar_layer_0` | every balanced colouring is separable in some realization; a realization blocking every colouring exists exactly when the fill has no spine; for `n ≥ 6` some colouring is blocked; a circuit obstruction persists along paths in general position |
| Proposition 10.4 | `Laminar.twoSections_iff_exists_thin`, `Laminar.thin_fill_classes_ncard`, `Laminar.twoSections_fill_classes_ncard`, `Laminar.separable_pairs_ncard` | `laminar_layer_6b3`, `laminar_layer_5` | a fill allows two sections at once exactly when some balanced colouring is thin; the counts of such fills and of separable pairs |
| Remark 10.6 | `Laminar.fill11_no_hamiltonian`, `Laminar.fill11_separable`, `Laminar.throughPlane_tp` | `laminar_layer_7` | the eleven-point fill with no Hamiltonian hull cycle, and the positive subspace of affine functions through a point |
| Remark 11.2 | `Laminar.consecutive_sine_ratio`, `Laminar.cyclic_value_irrational` | `laminar_trig_1` | `sin²(2π/N) / sin²(π/N) = 4 cos²(π/N)` for `N ≥ 2`, and `4 cos²(π/N)` is irrational for `N ≥ 7`; the identification with the cross ratio of the symmetric point is not formalized |
| Theorem D, scalar identities behind it | `Laminar.dualVolume_simplex`, `Laminar.dualVolume_stack`, `Laminar.polarAt_convexHull` | `laminar_dual_1` | the dual volume of a simplex is its simplex function, in every dimension, and attaching a vertex beyond a facet adds that simplex's function |

Theorems A, C and D as stated, Proposition 4.1, the results of Section 6 across a tiling, and those of Section 7 are
not formalized. Every remaining frozen statement is a lemma, an exact finite example or a control; together with the
paper location of each statement it is listed in `checks/result_mapping.json`.

## Contents

| Path | What it is |
|---|---|
| `lean/Laminar/`, `lean/Laminar.lean` | definitions and proofs (386 modules) |
| `lean/Challenge/` | the 22 frozen statement files: the statements with their proofs left out (`sorry`, by design) |
| `lean/comparator_<configuration>.json` | the 22 comparison configurations: 262 theorem names, permitted axioms `propext`, `Classical.choice` and `Quot.sound`; they list no definition holes, so every definition a statement uses is compared by value |
| `lean/verification/` | 28 mathematical controls: most take a compared statement, drop or weaken a hypothesis or change a definition it uses, and prove on an explicit example that the changed statement fails |
| `lean/axioms.lean` | `#print axioms` for every compared theorem |
| `checks/result_mapping.json` | every configuration with its theorem names and the place in the paper each one concerns |
| `checks/certificates/` | the classification of six points with a rank-two Gale dual from the paper's appendix (its 64-row table, `classification.json`), with a standalone exact checker and its README; the paper's record also distributes these three files, as `laminar_certificates.zip` ([10.5281/zenodo.25214895](https://doi.org/10.5281/zenodo.25214895)) |
| `MANIFEST.json`, `verify_manifest.py` | every distributed file with its SHA-256, and a read-only checker |
| `RIGHTS.md` | licences |

## Reproducing the Lean check

With Elan and Lake installed, run from `lean/`:

```sh
lake exe cache get
lake build
lake build Challenge verification
lake env lean axioms.lean
```

The toolchain is `leanprover/lean4:v4.36.0`, and `lake-manifest.json` pins Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`). Do not run `lake update` to reproduce this snapshot.
The first `lake build` builds the 386 library modules; the second builds the frozen statement files, which report
their `sorry` by design, and the controls. `axioms.lean` reports only `propext`, `Classical.choice` and `Quot.sound`
for every compared theorem.

Building one module at a time with one Lean thread, the largest resident memory of a single module was about 8 GB
(`Laminar.RealizeSevenPathData`, including Mathlib's memory-mapped files). Allow about 10 GB per concurrent Lean
process.

## The classification of six points

The paper's appendix on six points with a rank-two Gale dual classifies their 64 sign words and checks the
4096 choices of inherited facets on the 16 convex words. That check is exact and separate from the Lean library. It
needs only the Python standard library. Run from `checks/`:

```sh
python3 -B certificates/checker.py certificates/classification.json
```

It prints a JSON summary with `"status": "PASS"` and exits 0; `checks/certificates/README.md` describes it and its
controls.

## The comparison check

The configurations are for the Comparator tool for Lean, which ships with the Lean 4.36 toolchain as `lake
comparator`; it reads one configuration per file. Each names a frozen statement file, the module that proves it, the
theorem names, and the permitted axioms.

After the builds above, run from `lean/`:

```sh
mkdir -p .lake/comparator-logs
for f in comparator_*.json; do
  g=$(basename "$f" .json)
  lake comparator --config "$f" --paranoid > ".lake/comparator-logs/$g.log" 2>&1
  echo "$g: exit $?"
done
```

Each configuration should print `exit 0`, and its log should end with `Your solution is okay!`. With `--paranoid`, the
proofs must satisfy Lean's kernel and the five other checkers bundled with the toolchain (`leanchecker-paranoid`,
`lean4lean`, `nanoda`, `con-leche` and `con-ron`), and the log has six lines ending in `kernel accepts the solution`,
from `Lean paranoid` to `Lean default`; without `--paranoid`, only Lean's kernel runs. Exit code 1 means rejected, and
2 that the run could not start (for example, no `bwrap`, or a configuration it cannot read). `lake comparator` builds
and exports the two modules itself, inside a `bwrap` sandbox that hides the home directories, so the dependencies must
lie inside the project, in `lean/.lake/packages`, where `lake exe cache get` puts them. `lake comparator --help`
describes the sandbox and the options `--challenge-from-export` and `--solution-from-export`, which judge exports made
beforehand with the toolchain's `leanexport`.

A Comparator run of 14 December 2026 on this revision, with Lean 4.36.0 and all six checkers bundled with it,
accepted all 22 configurations (262 statements) in every checker. It judged exports of the challenge and solution
modules made with the toolchain's `leanexport` from a build of these sources. In the same run a deliberately changed
statement was rejected, and a frozen statement file submitted as its own proof was rejected for its `sorry`. The run
records are not part of this folder.

Kernel acceptance establishes that the proofs prove the frozen statements; it does not establish that the frozen
statements say what the paper says. That reading is the subject of the paper's reading edition.

## Scope

- No result of the paper is formalized beyond what is listed above, and the library makes no claim about paths that
  leave general position.
- Comments in several modules cite labels of earlier drafts of the paper and row identifiers (`LTC-n`) of the
  paper's claim manifest; they are historical.
- The finite examples are exact rational computations checked by Lean's kernel, some with `decide +kernel`; no
  compiled code is trusted.
