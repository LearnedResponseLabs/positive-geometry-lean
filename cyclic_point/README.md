# Regular cyclic point: formal source

This source accompanies the two proof candidates on Plucker participation at the regular cyclic point and on collision cells. It is the `cyclic_point/` component of `positive-geometry-lean`, added in version 0.2.0; version 0.6.1 revised its checking instructions only. External mathematical review remains pending.

**Status.** The reading edition's check of these statements against the paper is in progress (internal certification pending).

## What checking means

The 68 entries of `lean/comparator.json` cover 193 distinct theorem names. Several entries overlap. Each enables nanoda. A comparison checks the frozen statement and selected definitions against the solution, rejects unpermitted axioms, replays the solution through the default Lean kernel, and then checks it with nanoda. The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`. The checker also checks the axioms of 6 additional theorems in `verification.Layer7Controls`, applying the same allowlist. The frozen challenges contain deliberate proof placeholders; they are specifications, not proofs.

These checks do not validate the translation from geometric prose to the formal definitions, establish external review, or turn finite examples into universal results. A theorem is proved with all its stated hypotheses. The matrix conventions use increasing signed maximal minors and equality of row spans.

## Results in the papers

### The regular cyclic point maximizes Plucker participation

| Result label | Formal status | Checked statements |
|---|---|---|
| `thm:main` | proved | `CyclicPoint.Layer6.flagship`, `CyclicPoint.Layer6.karp_part`, `CyclicPoint.Layer6.cyclicValue_self` |
| `prop:comass-reduction` | proved under stated hypotheses | `CyclicPoint.Layer8b.part_mul_gram`, `CyclicPoint.Layer8b.part_le_sq_comass`, `CyclicPoint.Layer8b.part_eq_sq_comass_iff` |
| `lem:exterior-identities` | proved | `CyclicPoint.Layer4.signMatrix_pf`, `CyclicPoint.Layer8b.allOnes_even_eq`, `CyclicPoint.Layer8b.allOnes_odd_eq` |
| `lem:spectrum-rn` | proved under stated hypotheses | `CyclicPoint.Layer6.evenFourier_orthonormal`, `CyclicPoint.Layer6.evenFourier_eigen`, `CyclicPoint.Layer6.evenPairs_order`, `CyclicPoint.Layer6.evenFourier_top` |
| `lem:spectrum-eta-perp` | proved under stated hypotheses | `CyclicPoint.Layer6.oddFourier_frame`, `CyclicPoint.Layer6.oddFourier_eigen`, `CyclicPoint.Layer6.oddPairs_order`, `CyclicPoint.Layer6.oddFourier_top` |
| `lem:wirtinger` | proved under stated hypotheses | `CyclicPoint.Layer8.skewNormalForm_exists`, `CyclicPoint.Layer8.compression_interlacing`, `CyclicPoint.Layer8.interlacing_equality`, `CyclicPoint.Layer8.powerForm_eval`, `CyclicPoint.Layer8.wirtinger_value`, `CyclicPoint.Layer8.wirtinger_rigid` |
| `rem:rigidity-clause` | proved under stated hypotheses | `CyclicPoint.Layer8.wirtinger_rigid`, `CyclicPoint.Layer6.evenPairs_order`, `CyclicPoint.Layer6.oddPairs_order` |
| `lem:wedge-line` | proved under stated hypotheses | `CyclicPoint.Layer8b.wedgeOne_eval`, `CyclicPoint.Layer8b.wedge_line_comass`, `CyclicPoint.Layer8b.wedge_line_rigid`, `CyclicPoint.Layer8b.wedge_eta_comass`, `CyclicPoint.Layer8b.wedge_powerForm_perp` |
| `prop:comass-values` | proved under stated hypotheses | `CyclicPoint.Layer8b.comass_allOnes_even`, `CyclicPoint.Layer8b.comass_allOnes_odd` |
| `cor:signed-oriented-planes` | proved under stated hypotheses | `CyclicPoint.Layer6.flagship_bound`, `CyclicPoint.Layer6.flagship_equality` |
| `lem:fourier-minors` | proved in part | `CyclicPoint.Layer6.karp_even_frame`, `CyclicPoint.Layer6.karp_odd_frame`, `CyclicPoint.Layer6.karp_minor`, `CyclicPoint.Layer6.karp_positive`, `CyclicPoint.Layer6.karp_twistedShift` |
| `cor:uniqueness` | proved under stated hypotheses | `CyclicPoint.Layer6.flagship`, `CyclicPoint.Layer6.flagship_equality` |
| `cor:tnn` | proved under stated hypotheses | `CyclicPoint.Layer9.nonneg_bound_equality`, `CyclicPoint.Layer9.nonneg_boundary_strict`, `CyclicPoint.Layer9.zero_minor_strict` |

The exact corresponding names and comparison groups are in `checks/result_mapping.json`.

### The regular cyclic point on the boundary

| Result label | Formal status | Checked statements |
|---|---|---|
| `thm:main` | not formalized | None |
| `thm:weighted-positivity` | proved under stated hypotheses | `CyclicPoint.Layer3.evenExistence`, `CyclicPoint.Layer3.evenPositivity`, `CyclicPoint.Layer3.oddExistence`, `CyclicPoint.Layer3.oddPositivity`, `CyclicPoint.Layer3.topEigenspace_unique` |
| `thm:collision` | proved in part | `CyclicPoint.Layer5.collisionCell_iff`, `CyclicPoint.Layer5.collision`, `CyclicPoint.Layer5.collision_seam`, `CyclicPoint.Layer5.collision_fixed`, `CyclicPoint.Layer5.collision_clean`, `CyclicPoint.Layer5.collision_even`, `CyclicPoint.Layer5.collision_odd` |
| `thm:value` | proved in part | `CyclicPoint.AllRank.collision_multiset`, `CyclicPoint.Layer5.collision_even`, `CyclicPoint.Layer5.collision_odd`, `CyclicPoint.Layer7.rank_two_value`, `CyclicPoint.AllRank.rank_three_value` |
| `lem:Ginv` | proved in part | `CyclicPoint.Layer5.part_twistedShift`, `CyclicPoint.Layer5.samePlane_twistedShift`, `CyclicPoint.Layer5.twistedShift_iterate` |
| `rem:attainment` | proved in part | `CyclicPoint.Layer5.collision`, `CyclicPoint.Layer5.collision_clean` |
| `prop:clean` | proved under stated hypotheses | `PG.cleanBound`, `PG.uniformPart`, `CyclicPoint.cleanRepresentative`, `CyclicPoint.cleanRepresentativeBound`, `CyclicPoint.Layer5.samePlane_of_plucker` |
| `prop:reduction` | proved in part | `PG.varianceIdentity`, `PG.averaging`, `CyclicPoint.Layer5.collision_minor`, `CyclicPoint.Layer5.blockAveraging`, `CyclicPoint.Layer5.unreduce_part` |
| `thm:unique` | proved in part | `CyclicPoint.Layer5.adjacent_collision`, `CyclicPoint.Layer5.collision_fixed`, `CyclicPoint.Layer5.weighted_even`, `CyclicPoint.Layer5.weighted_odd` |
| `rem:positivity` | proved under stated hypotheses | `CyclicPoint.Layer3.evenExistence`, `CyclicPoint.Layer3.evenPositivity`, `CyclicPoint.Layer3.oddExistence`, `CyclicPoint.Layer3.oddPositivity` |
| `prop:positivity-k2` | proved under stated hypotheses | `CyclicPoint.Layer3.evenPositivity` |
| `prop:positivity-k3` | proved under stated hypotheses | `CyclicPoint.Layer3.oddPositivity` |
| `prop:positivity-even` | proved under stated hypotheses | `CyclicPoint.Layer3.evenPositivity`, `CyclicPoint.Layer1.disjointEven`, `CyclicPoint.Layer1.tieIdentity`, `CyclicPoint.Layer1.evenNonnegative`, `CyclicPoint.Layer1.strictEdge`, `CyclicPoint.Layer1.exchangeConnected`, `CyclicPoint.Layer3.compound_gram_top_bound` |
| `prop:positivity-odd` | proved under stated hypotheses | `CyclicPoint.Layer3.oddPositivity`, `CyclicPoint.Layer1.contractionCoordinates`, `CyclicPoint.Layer1.projectionElimination`, `CyclicPoint.Layer1.oddFactorization`, `CyclicPoint.Layer1.oddNonnegative`, `CyclicPoint.Layer1.oddStrictEdge`, `CyclicPoint.Layer3.det_rankOne_update`, `CyclicPoint.Layer3.compound_rankOne_update` |
| `lem:simple` | not formalized as stated | `CyclicPoint.Layer3.evenExistence`, `CyclicPoint.Layer3.oddExistence` |
| `rem:discrete` | not formalized | None |
| `rem:value` | proved in part | `CyclicPoint.Layer7.rank_two_value`, `CyclicPoint.Layer7.rank_two_multiset` |
| `prop:k2value` | proved under stated hypotheses | `CyclicPoint.Layer7.charpoly_weightedSign`, `CyclicPoint.Layer7.charpoly_sizes`, `CyclicPoint.Layer7.rankTwo_top`, `CyclicPoint.Layer7.rank_two_value`, `CyclicPoint.Layer7.rank_two_multiset`, `CyclicPoint.Layer7.rankTwoPoly_roots` |
| `prop:oddcharpoly` | proved in a different form | `CyclicPoint.AllRank.charpoly_compressed_pos`, `CyclicPoint.AllRank.charpoly_gram_compressed` |
| `lem:location` | not formalized | None |
| `cor:k3value` | proved under stated hypotheses | `CyclicPoint.AllRank.oddRootPoly_perm`, `CyclicPoint.AllRank.rank_three_value`, `CyclicPoint.AllRank.oddRootPoly_ones` |
| `cor:qminus1` | not formalized | None |
| `cor:clean-iff` | not formalized | None |

The exact corresponding names and comparison groups are in `checks/result_mapping.json`.

## Optional statements and supporting results

The optional pair-basis positivity statements and arctangent formulas are not accepted theorems. The older multiset statement in `CyclicPoint.Layer7` remains open; the all-rank formulation is proved. The dimension-free compressed characteristic-polynomial statement is false at dimension zero, as shown by `CyclicPoint.Layer7Controls.optional_O1_empty_counterexample`. The proved replacement assumes positive dimension. Helpers outside the comparison configuration are not included in the 193-name comparison claim.

## Standalone sources and dependencies

The source manifest pins the source revision and every source file. `TP.Defs`, `TP.CauchyBinet` and the 4 imported `LGV` modules are included byte for byte with their provenance and notices. No sibling `tp/` directory is needed. The Mathlib revision is pinned by `lean/lake-manifest.json`; the compiler version is in `lean/lean-toolchain`. The prebuilt dependency directories must be available locally before an offline run.

## Build and check

With the pinned compiler and cached dependencies, link the existing package directory to `lean/.lake/packages`. Do not update dependencies. Run the shipped `checks/check.py` command in `checks/README.md` for the full build and checks. For separate phases, run that command with `--phase build` before `--phase axioms`. The build compiles `verification.Layer7Controls` after the comparison roots and `Release`. Use that same build phase before any direct `lean axioms.lean` invocation described in `checks/README.md`, with the compiled libraries on `LEAN_PATH`.

The checker needs more than 100 GB of free disk on the file system that holds the extraction, and pinned revisions of Comparator, lean4export and nanoda; `checks/README.md` lists them with its other limits.

Run `python3 verify_manifest.py` before building. Generated `.lake/`, `out/` and Python cache directories are outside the source manifest.

## Reproduction status

Build and kernel observations are recorded in `checks/diagnostic.json` when supplied. A local diagnostic and an independently confined replay are distinct observations. No publication or external review follows from either.
