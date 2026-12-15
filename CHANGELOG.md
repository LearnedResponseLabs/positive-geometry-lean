# Changelog

This repository holds the Lean 4 formalizations of Learned Response Labs, one folder per project. This file records
each addition, newest first. The papers' results are proof candidates pending external review.

## 0.6.4 (2026-12-15): Luce result counts and the 0.6.3 archive DOI

No Lean file, check or retained report changed.

- Version 0.6.3 is archived as [10.5281/zenodo.25242583](https://doi.org/10.5281/zenodo.25242583). `CITATION.cff`, the README and the
  0.6.3 entry below give that DOI where they said it was to be assigned.
  [10.5281/zenodo.25099103](https://doi.org/10.5281/zenodo.25099103) resolves to the latest version.
- **`luce/`**: the total-variation and excedances note now has twelve numbered results. Its Subsection 3.1 adds
  Lemma 3.7, Theorems 3.8 and 3.9, Corollary 3.10 and Propositions 3.11 to 3.13, none of them formalized here. The
  README, its result table and `checks/result_mapping.json` count 70 numbered results in the two papers (58 in the
  cycles paper and twelve in the note) where they counted 63; `MANIFEST.json` records the two new digests. The cycles
  paper's counts are unchanged: eight results proved outright, ten derived from stated premises, one partially proved
  and 39 stated only. The result numbers in the README, the mapping and the Lean comments agree with the current
  numbering of both papers.

## 0.6.3 (2026-12-15): Luce statement locator

No Lean statement, definition or proof changed, and no check or retained report changed; only Lean comments were
corrected. This version is archived as [10.5281/zenodo.25242583](https://doi.org/10.5281/zenodo.25242583).

- **`luce/`**: the README, `checks/result_mapping.json` and the comment on `prop_mallows_tv` in
  `lean/LuceCycles/Statements/Section12.lean` identify the Mallows statement as Proposition 4.1 of the total-variation
  and excedances note. Version 0.6.2 called it Proposition 2.2, its number in an earlier revision of the note.
  The comments of six definition files in `lean/LuceCycles/Defs/` (`Clock`, `Displacement`, `NoClosure`, `Profiles`,
  `WindowPaths`, `WindowStops`) cited an earlier revision of the cycles paper, before its total-variation and
  excedance sections became the note and its critical-window two-point analysis and numerical sections were moved
  out. They now cite the current result of either paper where one corresponds, and otherwise say what the definition
  is for. `MANIFEST.json` records the new digests of the nine changed files. The other result numbers in the README,
  the result mapping and the Lean comments agree with the current numbering of both papers.

## 0.6.2 (2026-12-15): conj43 README numbering

No Lean file, check or retained report changed.

- **`conj43/`**, also the paper's source supplement, version 2026-12-15: the README cites the paper's statements by the
  numbering of its version of 11 December 2026. Version 0.6.1 used an earlier revision's numbers for some of them:
  Corollaries 15 and 16 (were 31 and 32), Lemma 11 (was 14), Lemmas 29–33 (were 17–21) and Lemma 37 (was 5). The
  repository README's tables follow, and its `conj43/` row cites that version of the paper
  ([10.5281/zenodo.25139932](https://doi.org/10.5281/zenodo.25139932)) in place of the version of 26 October 2026.

## 0.6.1 (2026-12-14): corrections after an outside review

No frozen statement, definition or proof changed; only the comments of two `og/` Lean files were reworded. Version
0.6.0 and version 0.6.1 were tagged without separate archives. The reserved DOI
[10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) is assigned to version 0.6.2. The entries for earlier
versions keep the paper numbers and titles of their time.

- **`conj43/`**, also the paper's source supplement, version 2026-12-14:
  - `checks/scripts/check_measurement_gradient.py` creates `checks/out/` before writing its report. On a fresh
    extraction it used to check every point and then stop with an error. `checks/scripts/validate_table_abstractions.py`
    now exits 1 when a pool fails; it used to print the failures and exit 0.
  - `lean/comparator/` holds the 21 comparison groups one per file, the form that Lean 4.36's `lake comparator` reads;
    it rejects the grouped files `comparator_loops.json` and `comparator_reduction.json` as malformed. In
    `comparator_interface.json` the interface group's solution is now `Conj43.InterfaceProofs`, which holds its eight
    proofs, in place of the definitions-only `Conj43.Interface`. On 2026-12-14 all 21 files were judged with
    `lake comparator --paranoid` and accepted by all six checkers; the logs are in `checks/retained/`.
  - The count is 136 configured statements: the paper's 133 and three non-vacuity witnesses that the paper does not
    name. The 0.5.0 entry below and the table of the README said 133.
  - `lean/axioms_all.lean` prints the axioms of all 136 names.
- **`og/`**: the README separates what is proved from what is not formalized, states that the partner assignments of
  `OG.resolution_drop` are hypotheses, and keeps the `layer_0` exception (five checkers) next to the counts. It maps
  `OG.bc_chart_i` to the identity in the proof of Theorem 7.2 of OG I, states Lemma 4.34 of OG II for the weight
  constant `K = C(n,2)^2 + 1` that Lean uses, and gives the combinatorial content of Lemmas 4.13 and 4.16 and
  Proposition 4.28 of OG II that Lean states; `checks/result_mapping.json` follows. The README and the mapping now use
  the papers' new titles, *The Positive Orthogonal Grassmannian I: Matching Strata, Frobenius Splittings and Rational
  Singularities* and *II: Positive Geometry and Canonical Forms of Planar Ising Models*, and their numbering after the
  restructuring of 14 December 2026. The header comments of `lean/Challenge/Layer4.lean` and `lean/OG/Layer4Defs.lean`
  no longer use internal working terms; no Lean token outside the comments changed, and `layer_4` was judged again.
- **`laminar/`**: the README and `checks/result_mapping.json` use the paper's new title, *Laminar Split Tilings,
  Stacked Polytopes and Canonical Forms*, and its numbering after the restructuring of 14 December 2026.
  `checks/certificates/` holds the classification of the paper's appendix on six points with a rank-two Gale dual (its
  64-row table and an exact checker), which the paper's record also distributes.
- **`conj43/`, `laminar/`, `og/`**: `verify_manifest.py` compares the complete file set of an extraction, and its
  checks are explicit tests, which `python3 -O` does not remove. Each README gives the `lake comparator --paranoid`
  commands.
- **`cyclic_point/`**: `checks/README.md` pins the Comparator, lean4export and nanoda revisions, states the checker's
  100 GB free-disk requirement, its 50 GB output stop and its other limits, and says that the checker sets
  `NANODA_BIN` itself.
- **`luce/`**: the README states that the total-variation note's four Lean statements are statement coverage only.
- **This README** states, project by project, what is proved outright, what is proved from stated hypotheses, and what
  is stated only or not formalized, and how each project's configurations become runs.

The papers' results remain proof candidates pending external review.

## 0.6.0 (2026-12-14): `laminar` and `og`

Two projects, both on Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`).
Tagged without a separate archive.

- **`laminar/`** accompanies *Laminar Split Tilings: Canonical Forms, Fisher Fibers and Weighted Santaló Points*.
  22 Comparator configurations compare 262 frozen statements, all proved. Up to the translation of definitions
  they state in full Propositions 4.2, 4.3, 7.4, 7.5 and 7.10, Corollary 7.6 and Proposition 7.9 (b) of the paper
  (which point sets admit a laminar fill, and the planar sections of stacked fills), and parts of further results,
  among them the tetrahedron clauses of Proposition 5.1, the flow on one tetrahedron of Section 6, and Remarks 7.13
  and 7.16. Theorems A, C and D as stated are not formalized. The library also holds 28 mathematical controls, each
  proving that a weakened or altered statement fails on an explicit example.
- **`og/`** accompanies *Matching Strata and Integral Models of the Orthogonal Grassmannian* and *Canonical Forms
  and Deck Models for the Positive Orthogonal Grassmannian*. 7 configurations compare 105 frozen statements, all
  proved: matching-order and pivot combinatorics, the paired-chart identities, the exponent support of the standard
  chart's facet product with the normalization and Frobenius semilinearity of its trace splitting for every odd
  prime and every `n ≥ 2`, and the staircase matching, trajectory and leading-monomial calculations. It fetches
  Mathlib through PaperLib, as `conj43/` does, and carries unchanged copies of `conj43/`'s `TP/Defs.lean` and
  `LGV/`.

Every configuration of both projects was judged on Lean 4.36 with the six checkers bundled with the Comparator, and
accepted by all six, except `og`'s `layer_0`, which five accepted; the sixth was not run on it for lack of memory.
The papers' results remain proof candidates pending external review.

## 0.5.0 (2026-12-12): `conj43` on Lean 4.36

The folder `conj43/` now holds exactly the files of the paper's source supplement version 2026-12-12
([10.5281/zenodo.25117389](https://doi.org/10.5281/zenodo.25117389)), replacing version 2026-10-26:

- **Lean 4.36.0.** The project moves from Lean 4.33.0-rc1 to Lean 4.36.0 and fetches Mathlib through the PaperLib
  library; `lean/lake-manifest.json` pins the exact revisions.
- **136 frozen statements, all proved** (123 before): the paper's 133 and three non-vacuity witnesses. (This line
  said 133 until 0.6.1.) The ten new ones formalize the additions to the paper's section
  6: the sharp constant grows with the cycle length, so it is at least $\tan\eta/3$; a Laplacian sandwich and an
  inverse-Lipschitz bound that name no partition; and, for the directed triangle, that both constants are attained,
  that the inverse bound is exact, and that the inverse is not uniformly continuous on the gradient image of the
  chamber. Three statements not named in the paper check that the hypotheses of the shift, the sandwich and the
  inverse-Lipschitz bound can hold together.
- **The crossing adapter** now comes from the general-cell dimer route (`lean/DimerRoute/`), where it moved; its
  frozen statement is unchanged apart from its import path.
- `lean/SOURCE_MANIFEST.json` lists every file's origin and the files that differ from their source revision (build
  files, configurations and comment-only edits).

Every Comparator group was re-judged on Lean 4.36 with six checkers, and a fresh build from the archive passed. The
paper's results remain proof candidates pending external review.

## Archive DOIs (2026-12-11)

Versions 0.2.0 and 0.4.0 are now archived on Zenodo, each as the whole repository at its tag:
[10.5281/zenodo.25099104](https://doi.org/10.5281/zenodo.25099104) and
[10.5281/zenodo.25107936](https://doi.org/10.5281/zenodo.25107936); all versions:
[10.5281/zenodo.25099103](https://doi.org/10.5281/zenodo.25099103). Version 0.1.0's `conj43` is archived as
[10.5281/zenodo.23676891](https://doi.org/10.5281/zenodo.23676891). No code changed.

## 0.4.0 (2026-12-05): `luce`

The formal library now includes the conditional derivation of Lemma 10.6 and its supporting TwoPaths development. Coverage is eighteen full numbered cycles statements: eight outright and ten from stated premises, plus Proposition 9.2(b). Lemma 10.6 assumes the Lean statements of Lemmas 10.1 and 10.5; the latter packages clock estimates with singleton supply. Both premises remain unproved.

The composed outright proof of Proposition 9.3 has its own comparison group. Ten groups select 61 verification roots. The process note and coverage table distinguish these roots from numbered paper results, state the sequence-dependent constant qualification for Theorem 2.10, and retain the note's unformalized Proposition 3.5 explicitly.

Held critical-window statements and their five dedicated derivation modules are omitted. Shared definitions needed by retained statements remain. The separate Poisson–Dirichlet bridge is not part of this release.

The update includes manifest verification, an offline verification runner, reproduction instructions, and explicit validation limits. The papers retain their proof-candidate and external-review qualifications.

Version 0.3.0 is reserved for the separate TP library release.

## 0.2.0 (2026-11-24): `cyclic_point`

The second project: the formalization accompanying *The regular cyclic point maximizes Plücker participation on the
positive Grassmannian* and a companion paper on collision cells, which follows. The folder `cyclic_point/` holds its
Lean source: 193 theorem names in 68 comparison configurations, all proved, covering the conclusions listed in the
paper's appendix. Its `README.md` gives the results by paper, the build and the checks; `MANIFEST.json` lists every
file with its SHA-256, and `verify_manifest.py` checks them. The paper's reading edition is at
https://learnedresponselabs.github.io/editions/cpf/; its check of these statements against the paper is in progress
(internal certification pending). This version is not yet archived; `CITATION.cff` asks for its release tag until
it is.

## 0.1.0 (2026-10-26): `conj43`

The first project: the formalization accompanying *Galashin's Conjecture 4.3 via a convex gradient*
(https://doi.org/10.5281/zenodo.23676807). The folder `conj43/` holds exactly the files of the Lean source supplement
deposited on Zenodo with the paper (version 2026-10-26, https://doi.org/10.5281/zenodo.23676891). What changed in the
paper and its Lean source since the version circulated in August 2026:

### The paper

**Corrections.** Places where the August text was wrong as written:
- The row-difference proposition assumed that the induced permutation has no fixed point, while the conjecture allows
  coloops. Coloops are now handled directly, and an identity on half-open arcs is restated so that it holds for them.
- The directed edge angle used the raw label difference, so the logarithm of its sine was undefined on wrapped edges.
  The text now uses the affine lift $\theta_{j+n}=\theta_j+\pi$ throughout.
- The extension of Galashin's Proposition 5.12 to collisions of non-crossing labels used a density argument that fails
  when the crossing graph is disconnected. The proof now applies Proposition 5.12 on the gauge slice, where Lemma 5.13
  makes it hold, and extends to the chamber by component shifts. Open-cell membership at collisions is now credited to
  Proposition 4.2 with Definition 1.8 and eq. (2.6), not to Theorem 6.9.
- A supporting strict inequality is restricted to its open interval, the shift corollary derives its bounded-affine type
  from looplessness, the claim that every strand is a coloop when the crossing graph is empty is corrected, and the
  graph-Laplacian sandwich (Corollary 29) now assumes at least one crossing edge.

**New results.**
- Corollary 31: each point of the gradient's image on the gauge slice has exactly one preimage there, the unique
  minimizer of the tilted potential.
- Corollary 32: the ordinary necklace coordinates embed the critical cell, with an explicit inverse.
- Corollary 33: the critical cell is a real-analytic embedded submanifold of the real open positroid variety, and the
  measurement map is a real-analytic diffeomorphism.
- Lemma 14 (a closed walk of total advance $n$ is simple) and a named lemma on half-open arcs.
- Remark 8: a proof candidate for cells with loops, outside what the paper claims.

**Exposition.** Twenty-seven figures, where the August text had none, several drawn from values computed in Lean; a
worked five-label example (Appendix B); Lemma 20 and Lemma 5 drawn on actual instances (Appendix E); the two proofs of the winding-one partition in a new order, the formalized
window induction first; and corrected citations to Postnikov and to Oh–Postnikov–Speyer. Statement numbers moved: the
partition is now Proposition 15 (was 8), the sharp cycle inequality Theorem 28 (was 20) and the Laplacian sandwich
Corollary 29 (was 21).

**Formal status.** Table 1 in Appendix A gives the formal status of each numbered result.

### The Lean source (`conj43/`)

123 frozen statements, all proved with only the standard axioms, each proof checked against its frozen statement by
the Lean Comparator. They cover:
- the cotangent cycle inequality and its sharp form;
- the row-difference identity;
- the winding-one partition and its cycle count, and the window lemmas as the paper states them;
- the assembled Hessian, the potential, its gradient and its convexity on the gauge slice, and the variational inverse;
- the combinatorial and slice parts of the component reduction (Lemma 5).

Lean constructs neither Galashin's measurement map nor the Muller–Speyer twist. So Theorem 1, Corollary 32 and the
measurement half of Lemma 5 are proved *conditionally*: their hypotheses stand for the cited results, and Appendix A of
the paper states each one in mathematical notation. Lean also transcribes Galashin's definitions and proves that the
paper's encodings agree with them.
