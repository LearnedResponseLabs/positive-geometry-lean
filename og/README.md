# The positive orthogonal Grassmannian: Lean statements and proofs

This folder accompanies *The Positive Orthogonal Grassmannian I: Matching Strata, Frobenius Splittings and Rational
Singularities* (MS) and *The Positive Orthogonal Grassmannian II: Positive Geometry and Canonical Forms of Planar
Ising Models* (CF). The papers' results are proof candidates pending external review. Their numbers below are those of
the papers as restructured on 14 December 2026. The compared statements cover matching order and pivot combinatorics,
the paired-chart identities, the polynomial identities behind the Frobenius splitting of the standard affine chart in
odd prime characteristic, and the staircase matching, trajectory and leading-monomial calculations. They supply
algebraic and combinatorial ingredients of the papers' geometric arguments; no geometric statement about the
orthogonal Grassmannian is formalized.

There are 105 distinct frozen statements, in 7 comparison configurations. Every one is proved, and each proof uses
only the axioms `propext`, `Classical.choice` and `Quot.sound` (some use fewer). Six checkers bundled with the
Comparator accepted every configuration, with one exception: `layer_0` (20 statements) was accepted by five of them,
and the sixth, `con-ron`, was not run on it (see *The comparison check*).

## Proved, in part, or not formalized

Every Lean statement in the table below is proved outright: none takes a hypothesis standing for a published result
that Lean does not construct. Their hypotheses are part of what they state; for example, the partner assignments of
`OG.resolution_drop` and the vanishing minors of `OG.bc_chart_i` are hypotheses, not conclusions. Most rows cover only
part of the paper statement they name, and say which part; the rest of that statement is not formalized. The
geometric results of both papers (the orthogonal Grassmannian and its matching strata, closure orders, normality, the
classification of poles and the canonical forms) are not formalized at all: they rest on the papers' proofs and
await mathematical review.

## What the frozen statements formalize

The statements are written in a matching and list model with the library's own definitions (`OG.Matching`,
`OG.IsBasis`, `OG.liftable`, `OG.S` and others). Matching them with the papers' statements is a reading of the
definitions against the papers, made by hand; it is not itself machine-checked.

| Paper | Main Lean statements | Configuration | What they state |
|---|---|---|---|
| MS Lemma 2.6 | `OG.liftable_exists`, `OG.A_empty_iff_top` | `layer_1b` | every matching other than the top matching has a liftable index, and conversely |
| MS Lemma 2.7 (the formula) | `OG.resolution_drop` | `layer_1b` | for endpoints `x < y < z < w`, a matching `t` pairing `x` with `z` and `y` with `w`, and a matching `s` pairing `x` with `y` and `z` with `w` and agreeing with `t` at every other point (these partner assignments are hypotheses), the crossing number drops by `1 + 2 joins`: `xing t - xing s = 1 + 2 * joins t (arc y z) (arc w x)`, where `joins` counts the chords of `t` joining the two open arcs; Lean writes the endpoints in linear order. The lemma's last sentence is not part of the statement |
| MS Lemma 2.8 | `OG.trichotomy` | `layer_1b` | the cyclic order of the endpoints, the two crossing-count and cover directions, and that an index is liftable exactly when it is in state B after the exchange; the clause that an index in state C is fixed by the exchange is not part of the Lean statement |
| MS Lemma 2.12, Theorem 2.13 | `OG.cover_lifting` | `layer_1b` | every allowed choice of simultaneous raises gives a cover, at most `C(n,2) - 1 - xing(σ)` raises are needed, and a raising list ending in an adjacent cover exists (the reduction to adjacent covers) |
| MS Lemma 2.14 | `OG.necklace_liftable` | `layer_1`, `layer_1b` | the necklace set at a liftable index contains `p` and `q`, omits their partners, and its next two entries are as stated |
| MS Theorem 2.15 | `OG.forced_pivot`, `OG.forced_pivot_basis` | `layer_1`, `layer_1b` | the clauses about the matching matroids: `Q_i` is a nonbasis of `M_ρ` and is the necklace set of `s_i ρ`, and `P_i` is a basis of both `M_ρ` and `M_{s_i ρ}`; arbitrary matroids with the given envelope and the Plücker trivializations are not formalized |
| MS Lemma 2.21 | `OG.adjacent_crossing` | `layer_1b` | a crossing-connected matching with at least two chords has an index in state B |
| MS Lemma 2.24 | `OG.bc_nonbasis` | `layer_1b` | if `σ ⋖ τ` and `i` is liftable for both, then `Q_i(σ)` is a nonbasis of `M_τ` |
| MS Lemmas 6.3, 6.5, 6.6, Proposition 6.4, Theorem 6.7 | `OG.Layer3.cut_pairs_count`, `OG.Layer3.minor_expansion`, `OG.Layer3.minor_degrees`, `OG.Layer3.degree_profile`, `OG.Layer3.degree_dichotomy` | `layer_3`, `layer_3b` | for every `n ≥ 2`: the counts `card(Z_j) = p_j` and `2 p_j + card(T_j) = n`; the expansion of the facet `F_j` as `2^{p_j}` times a signed sum of minors; the degree of each label in the monomials of `F_j` (one outside `T_j`, zero or two inside) |
| MS Theorem 6.8 | `OG.Layer3.trace_vacuity` | `layer_3`, `layer_3b` | for `n ≥ 2` and odd `p ≥ 3`, a sum of `p - 1` exponent vectors of `S_n` congruent to `-1` modulo `p` is `(p - 1)·1` |
| MS Theorem 6.10 | `OG.Layer3.newton_vertex`, `OG.Layer3.newton_coefficient`, `OG.Layer3.newton_unique_factorization`, `OG.Layer3.newton_lowest` | `layer_3b` | the squarefree monomial arises from one choice of monomial per factor, has coefficient `±2^N` with `N = C(n,2)`, and is a vertex of the Newton polytope |
| MS Theorem 6.11 | `OG.Layer3.chart_splitting`, `OG.Layer3.splitting_map`, `OG.Layer3.facets_compatible` | `layer_3b` (`facets_compatible` also `layer_3`) | for every `n ≥ 2` and every odd prime `p`, the map `φ = Tr(F_*(S_n^{p-1} ·))` on `F_p[a_ik : i < k]` satisfies `φ(1) = 1`, is additive and Frobenius semilinear, `φ(f^p g) = f φ(g)`, and maps `(F_j)` into `(F_j)` for each cyclic facet |
| MS Theorem 7.2 (the identity `A_1 C_1 = B_1 D_1` in its proof) | `OG.bc_chart_i` | `layer_1b` | over any commutative ring, if `ρ ⋖ τ`, `i` is liftable for both, and the maximal minors of a matrix vanish on every nonbasis of `M_{s_i τ}`, then `Δ_{Q_i(τ)} Δ_{P_i(ρ)} = Δ_{P_i(τ)} Δ_{Q_i(ρ)}`. The Lean proof is direct: the two pivots either agree or differ by an exchange, and in the second case a signed three-term Plücker relation gives the identity (`OG/BCChart.lean`). The paper argues instead through a `GL_2` action on the positroid variety. The closure order that the theorem states is not formalized |
| MS §1, the paired chart | `OG.lift_eta_lift`, `OG.lift_isotropic`, `OG.plucker_compl` | `layer_0`, `layer_1b` | the matrix identities of the paired chart and the complementary-minor symmetry |
| CF Lemmas 4.12, 4.13, 4.16 | `OG.L4.build_consecutive`, `OG.L4.exchange_xing`, `OG.L4.trajectory_transversal` | `layer_4` | 4.12: an edge of a build joining two final boundary vertices joins cyclically consecutive labels. 4.13, its combinatorial content: an exchange at a gap whose two positions are not partners changes the crossing number by one, up when the two chords do not cross and down when they do; that a boundary addition makes this exchange (the medial picture) is not formalized. 4.16, its combinatorial content: for a gap list taking the empty matching to the top, the trajectory of each facet set at every prefix is a transversal of the matching at that prefix; the value 1 of the minor at the empty flag is not formalized |
| CF Theorem 4.14 | `OG.L4.staircase_build` | `layer_4` | the gap sequence `B_n` has `C(n,2)` legal moves and ends at the top matching (its matching part; the presentation and the dominance of the measurement are not formalized) |
| CF Proposition 4.23 | `OG.L4.V_staircase` | `layer_4` | along `B_n`, a trajectory set of a facet interval that splits the gap at a move is not a basis of the matching before the move (the matching form of the condition the paper states for chart minors) |
| CF Propositions 4.28, 4.29, Lemma 4.30 | `OG.L4.record_count`, `OG.L4.record_sum`, `OG.L4.cj_staircase`, `OG.L4.Z_monomials` | `layer_4` | 4.28, its counting content: `card(E_j) - v = c_j` for every gap list, and along `B_n` the spike count is `v` and `Σ_j card(E_j) = C(n,2) + n v`; the conversion of the scalar `abs(C_G)` is not formalized. `c_j = p_j` on the staircase (4.29), and the monomials of `Z_T` for the explicit build (4.30) |
| CF Lemma 4.34 for `K = C(n,2)^2 + 1`, Proposition 4.35 | `OG.L4.leading_monomial`, `OG.L4.leading_matrix_det` | `layer_4` | the unique minimum-weight monomial of each `Z_kl` at the staircase presentation, for the weight `w_e = K + pos(e)` with `K = C(n,2)^2 + 1` (`weight` in `OG/Layer4Defs.lean`); and `abs (det L) = 2^v`. The paper allows every integer `K > C(n,2)^2`. Every position sum lies between `0` and `C(n,2)^2`, so each such `K` orders the squarefree monomials first by degree and then by position sum, and gives the same minimum; that extension is not part of the Lean statement |

The other compared statements are further lemmas (for example `OG.top_uniform`, MS Lemma 2.5, and
`OG.Layer3.sum_class_partition`, MS Lemma 6.9), finite tables through rank four, implementation identities, and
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
comparator`; it reads one configuration per file. `layer_1` and `layer_3` compare the subsets completed first;
`layer_1b` and `layer_3b` compare all of their frozen statements.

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

A Comparator run of 14 December 2026 on the Lean files of version 0.6.0, with Lean 4.36.0, accepted all 7
configurations (105 statements). It judged exports of the challenge and solution modules made with the toolchain's
`leanexport` from a build of these sources. Every configuration was accepted by all six checkers bundled with the
Comparator, except `layer_0`, which five of them accepted: the sixth, `con-ron`, needs more than the 12 GB of memory
that run allowed for `layer_0`, and was not run on it. In the same run a deliberately changed statement was rejected,
and a frozen statement file submitted as its own proof was rejected for its `sorry`. Version 0.6.1 rewords only the
header comments of `lean/Challenge/Layer4.lean` and `lean/OG/Layer4Defs.lean`; `layer_4`, the one configuration whose
modules import them, was judged again on the reworded files and accepted by all six checkers, its challenge and
solution exports were byte for byte those of version 0.6.0, and `axioms.lean` reported only the three permitted axioms
for all 105 names. The run records are not part of this folder.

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
