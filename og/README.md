# The positive orthogonal Grassmannian: Lean statements and proofs

This folder accompanies *Matching Strata and Integral Models of the Orthogonal Grassmannian* (MS) and *Canonical
Forms and Deck Models for the Positive Orthogonal Grassmannian* (CF). The papers' results are proof candidates pending
external review. The compared statements cover matching order and pivot combinatorics, the paired-chart identities,
the polynomial identities behind the Frobenius splitting of the standard affine chart in odd prime characteristic,
and the staircase matching, trajectory and leading-monomial calculations. They supply algebraic and combinatorial
ingredients of the papers' geometric arguments; no geometric statement about the orthogonal Grassmannian is
formalized.

There are 105 distinct frozen statements, in 7 comparison configurations. Every one is proved, and each proof uses
only the axioms `propext`, `Classical.choice` and `Quot.sound` (some use fewer).

## What the frozen statements formalize

The statements are written in a matching and list model with the library's own definitions (`OG.Matching`,
`OG.IsBasis`, `OG.liftable`, `OG.S` and others). Matching them with the papers' statements is a reading of the
definitions against the papers, made by hand; it is not itself machine-checked.

| Paper | Main Lean statements | Configuration | What they state |
|---|---|---|---|
| MS Lemma 2.4 | `OG.liftable_exists`, `OG.A_empty_iff_top` | `layer_1b` | every matching other than the top matching has a liftable index, and conversely |
| MS Lemma 2.5 (the formula) | `OG.resolution_drop` | `layer_1b` | the resolution of a crossing changes the four endpoints' partners as in the formula, and no other partner; Lean writes the endpoints in linear order |
| MS Lemma 2.6 | `OG.trichotomy` | `layer_1b` | the cyclic order of the endpoints, the two crossing-count and cover directions, and that an index is liftable exactly when it is in state B after the exchange; the clause that an index in state C is fixed by the exchange is not part of the Lean statement |
| MS Lemma 2.10, Theorem 2.11 | `OG.cover_lifting` | `layer_1b` | every allowed choice of simultaneous raises gives a cover, at most `C(n,2) - 1 - xing(σ)` raises are needed, and a raising list ending in an adjacent cover exists (the reduction to adjacent covers) |
| MS Lemma 2.12 | `OG.necklace_liftable` | `layer_1`, `layer_1b` | the necklace set at a liftable index contains `p` and `q`, omits their partners, and its next two entries are as stated |
| MS Theorem 2.13 | `OG.forced_pivot`, `OG.forced_pivot_basis` | `layer_1`, `layer_1b` | the clauses about the matching matroids: `Q_i` is a nonbasis of `M_ρ` and is the necklace set of `s_i ρ`, and `P_i` is a basis of both `M_ρ` and `M_{s_i ρ}`; arbitrary matroids with the given envelope and the Plücker trivializations are not formalized |
| MS Lemma 2.19 | `OG.adjacent_crossing` | `layer_1b` | a crossing-connected matching with at least two chords has an index in state B |
| MS Lemma 2.22 | `OG.bc_nonbasis` | `layer_1b` | if `σ ⋖ τ` and `i` is liftable for both, then `Q_i(σ)` is a nonbasis of `M_τ` |
| MS Lemmas 3.3, 3.5, 3.6, Proposition 3.4, Theorem 3.7 | `OG.Layer3.cut_pairs_count`, `OG.Layer3.minor_expansion`, `OG.Layer3.minor_degrees`, `OG.Layer3.degree_profile`, `OG.Layer3.degree_dichotomy` | `layer_3`, `layer_3b` | for every `n ≥ 2`: the counts `|Z_j| = p_j` and `2 p_j + |T_j| = n`; the expansion of the facet `F_j` as `2^{p_j}` times a signed sum of minors; the degree of each label in the monomials of `F_j` (one outside `T_j`, zero or two inside) |
| MS Theorem 3.8 | `OG.Layer3.trace_vacuity` | `layer_3`, `layer_3b` | for `n ≥ 2` and odd `p ≥ 3`, a sum of `p - 1` exponent vectors of `S_n` congruent to `-1` modulo `p` is `(p - 1)·1` |
| MS Theorem 3.10 | `OG.Layer3.newton_vertex`, `OG.Layer3.newton_coefficient`, `OG.Layer3.newton_unique_factorization`, `OG.Layer3.newton_lowest` | `layer_3b` | the squarefree monomial arises from one choice of monomial per factor, has coefficient `±2^N` with `N = C(n,2)`, and is a vertex of the Newton polytope |
| MS Theorem 3.11 | `OG.Layer3.chart_splitting`, `OG.Layer3.splitting_map`, `OG.Layer3.facets_compatible` | `layer_3b` (`facets_compatible` also `layer_3`) | for every `n ≥ 2` and every odd prime `p`, the map `φ = Tr(F_*(S_n^{p-1} ·))` on `F_p[a_ik : i < k]` satisfies `φ(1) = 1`, is additive and Frobenius semilinear, `φ(f^p g) = f φ(g)`, and maps `(F_j)` into `(F_j)` for each cyclic facet |
| MS §1, the paired chart | `OG.lift_eta_lift`, `OG.lift_isotropic`, `OG.plucker_compl` | `layer_0`, `layer_1b` | the matrix identities of the paired chart and the complementary-minor symmetry |
| CF Lemmas 4.11, 4.12, 4.15 | `OG.L4.build_consecutive`, `OG.L4.exchange_xing`, `OG.L4.trajectory_transversal` | `layer_4` | consecutive builds, the change of the crossing count by one under an exchange, and that each trajectory set is a transversal |
| CF Theorem 4.13 | `OG.L4.staircase_build` | `layer_4` | the gap sequence `B_n` has `C(n,2)` legal moves and ends at the top matching (its matching part; the presentation and the dominance of the measurement are not formalized) |
| CF Proposition 4.22 | `OG.L4.V_staircase` | `layer_4` | along `B_n`, a trajectory set of a facet interval that splits the gap at a move is not a basis of the matching before the move (the matching form of the condition the paper states for chart minors) |
| CF Propositions 4.27, 4.28, Lemma 4.29 | `OG.L4.record_count`, `OG.L4.record_sum`, `OG.L4.cj_staircase`, `OG.L4.Z_monomials` | `layer_4` | the incidence count, `c_j = p_j` on the staircase, and the monomials of `Z_T` for the explicit build |
| CF Lemma 4.33, Proposition 4.34 | `OG.L4.leading_monomial`, `OG.L4.leading_matrix_det` | `layer_4` | the unique minimum-weight monomial of each `Z_kl` at the staircase presentation, and `abs (det L) = 2^v` |

The other compared statements are further lemmas (for example `OG.top_uniform`, MS Lemma 2.3, and
`OG.Layer3.sum_class_partition`, MS Lemma 3.9), finite tables through rank four, implementation identities, and
controls that alter a hypothesis or a construction and prove the altered statement false on an example; `checks/result_mapping.json`
lists every configuration with its theorem names and, where there is one, the paper statement each concerns.
`OG.top_coatoms_original`, a frozen statement of an earlier wording, is false at `n = 1` and is compared by no
configuration; its corrected form `OG.top_coatoms_corrected` is.

## Contents

| Path | What it is |
|---|---|
| `lean/OG/`, `lean/OG.lean` | definitions and proofs (182 modules) |
| `lean/TP/Defs.lean`, `lean/LGV/` | the matrix-minor conventions the definitions import: unchanged copies of the files of `conj43/lean/` |
| `lean/Challenge/` | the 8 frozen statement files, with their proofs left out (`sorry`, by design) |
| `lean/comparator_<configuration>.json` | the 7 comparison configurations: 105 distinct theorem names, permitted axioms `propext`, `Classical.choice` and `Quot.sound`; they list no definition holes, so every definition a statement uses is compared by value |
| `lean/verification/negative*/` | 24 false statements whose proofs must fail |
| `lean/axioms.lean` | `#print axioms` for every compared theorem |
| `checks/result_mapping.json` | the configurations, their theorem names, and the paper statement each corresponds to |
| `MANIFEST.json`, `verify_manifest.py`, `RIGHTS.md` | file hashes, a read-only checker, licences |

## Reproducing the Lean check

With Elan and Lake installed, run from `lean/`:

```sh
lake exe cache get
lake build
lake build Challenge
lake env lean axioms.lean
```

The toolchain is `leanprover/lean4:v4.36.0`. As in `conj43/`, `lake-manifest.json` pins PaperLib to
`e40841e338ca701766205118b02a9f4339ceef94` and, through it, Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(tag `v4.36.0`); `TP/Defs.lean` imports four PaperLib modules. Do not run `lake update`. `lake build` builds every
module under `OG/` with the copies under `TP/` and `LGV/`; `lake build Challenge` builds the frozen statement files,
which report their `sorry` by design. Each file under `verification/negative*/` should fail to compile, for example
`lake env lean verification/negative/Chart.lean`.

Two modules decide finite tables in Lean's kernel (`OG.Finite_closure_tables_small`, `OG.Finite_gamma_small`).
Building one module at a time with one Lean thread, the largest resident memory of a single module was about 7 GB
(`OG.Finite_gamma_small`, including Mathlib's memory-mapped files); allow about 10 GB per concurrent Lean process.

The eight `OG.Complete*` and `OG.Resolution*` modules are machine-generated case proofs; the kernel checks every case.
The program that wrote them is not part of this folder.

## The comparison check

The configurations are for the Comparator tool for Lean, which ships with the Lean 4.36 toolchain as `lake
comparator`. `layer_1` and `layer_3` compare the subsets completed first; `layer_1b` and `layer_3b` compare all of
their frozen statements. A Comparator run of 14 December 2026 on this revision, with Lean 4.36.0, accepted all 7
configurations (105 statements). Every configuration was accepted by all six checkers bundled with the Comparator,
except `layer_0`, which five of them accepted; the sixth (`con-ron`) needs more memory for it than that run allowed
and was not run on it. In the same run a deliberately changed statement was rejected, and a
frozen statement file submitted as its own proof was rejected for its `sorry`. The run records are not part of this
folder.

Kernel acceptance establishes that the proofs prove the frozen statements; it does not establish that the frozen
statements say what the papers say.

## Scope

- Lean labels are zero-based; the papers' are one-based. Lean's `N` in the rank-`n` statements is the papers' `n`.
- `OG/Layer4Defs.lean` differs from the text frozen before its proofs by one type ascription, `(g.val % 2 = 1 : Bool)`
  in `zFormula`, made when the library moved to Lean 4.36. The frozen statement file and the proofs import the same
  file.
- `OG.Defs` imports `TP.Defs`, whose `minor`, `maxMinor`, `TotallyNonneg` and related names are Mathlib and PaperLib
  definitions under the earlier names.
- Comments cite labels of an earlier draft of the papers; they are historical.
