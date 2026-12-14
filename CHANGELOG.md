# Changelog

This repository holds the Lean 4 formalizations of Learned Response Labs, one folder per project. This file records
each addition, newest first. The papers' results are proof candidates pending external review.

## 0.6.0 (2026-12-14): `laminar` and `og`

Two projects, both on Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`).
Archived as [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123).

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
- **133 frozen statements, all proved** (123 before). The ten new ones formalize the additions to the paper's section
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
