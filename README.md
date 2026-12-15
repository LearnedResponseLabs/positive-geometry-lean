# positive-geometry-lean

Lean 4 formalizations from [Learned Response Labs](https://learnedresponselabs.github.io), an independent research
program in positive geometry. Each folder is one project: a self-contained Lean
project (with Mathlib) that accompanies a paper, with frozen statement files and the configurations that check the
proofs against them. The papers' results are proof candidates pending external review.

## Projects

| Folder | Paper | What is formalized | Version |
|---|---|---|---|
| [`conj43/`](conj43/) | *Galashin's Conjecture 4.3 via a convex gradient* ([10.5281/zenodo.25139932](https://doi.org/10.5281/zenodo.25139932)) | 136 frozen statements in 21 comparison configurations, all proved, on Lean 4.36: the paper's 133 and three non-vacuity witnesses that the paper does not name. They cover the combinatorial and analytic steps of the argument, the sharp convexity bounds of its section 6 with the partition-free sandwich and its sharpness on the triangle, the paper's lemmas of the window induction and the component reduction, an interface with Lean transcriptions of Galashin's definitions, and the main theorem in a conditional form | 0.6.2, 2026-12-15 (Lean sources as in 0.5.0; README revised in 0.6.2); it is the paper's source supplement, version 2026-12-15 (all versions: [10.5281/zenodo.23676890](https://doi.org/10.5281/zenodo.23676890); version 2026-12-12, as in 0.5.0: [10.5281/zenodo.25117389](https://doi.org/10.5281/zenodo.25117389); version 0.1.0: [10.5281/zenodo.23676891](https://doi.org/10.5281/zenodo.23676891)) |
| [`cyclic_point/`](cyclic_point/) | *The regular cyclic point maximizes Plücker participation on the positive Grassmannian* ([10.5281/zenodo.25026343](https://doi.org/10.5281/zenodo.25026343)), and a companion paper on collision cells, to follow | 193 theorem names in 68 comparison configurations, all proved: the conclusions listed in the paper's appendix | 0.2.0, 2026-11-24 (checking instructions revised in 0.6.1); archived as [10.5281/zenodo.25099104](https://doi.org/10.5281/zenodo.25099104) |
| [`luce/`](luce/) | *Cycles of Luce Permutations Along a Temperature Path* ([10.5281/zenodo.24910727](https://doi.org/10.5281/zenodo.24910727)) and *Total Variation and Excedances of Luce Permutations Along a Temperature Path* | 62 Lean statement definitions; 18 full cycles statements proved (8 outright, 10 from stated premises), plus Proposition 9.2(b); four of the total-variation note's twelve numbered results are statement coverage only and the other eight are not formalized; 61 verification roots in 10 dual-kernel groups | 0.4.0, 2026-12-05 (README revised in 0.6.1; README, result mapping and Lean comments revised in 0.6.3, archived as [10.5281/zenodo.25242583](https://doi.org/10.5281/zenodo.25242583); README and result mapping revised in 0.6.4); archived as [10.5281/zenodo.25107936](https://doi.org/10.5281/zenodo.25107936) |
| [`laminar/`](laminar/) | *Laminar Split Tilings, Stacked Polytopes and Canonical Forms*, to follow | 262 frozen statements in 22 comparison configurations, all proved, on Lean 4.36; they state Propositions 4.2, 4.3, 9.4, 9.5 and 10.3, Corollary 9.6 and Proposition 10.2 (b) in full, and parts of further results; with the exact classification of the paper's appendix on six points | 0.6.0, 2026-12-14 (classification files and README added or revised in 0.6.1); included in the 0.6.2 archive at [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) |
| [`og/`](og/) | *The Positive Orthogonal Grassmannian I: Matching Strata, Frobenius Splittings and Rational Singularities* and *The Positive Orthogonal Grassmannian II: Positive Geometry and Canonical Forms of Planar Ising Models*, to follow | 105 frozen statements in 7 comparison configurations, all proved, on Lean 4.36: matching-order combinatorics, the standard chart's trace splitting in odd characteristic, and the staircase calculations. Six checkers accepted every configuration but `layer_0`, which five accepted | 0.6.0, 2026-12-14 (README and result mapping revised in 0.6.1); included in the 0.6.2 archive at [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) |

More projects will be added here, each in a folder of its own: the total-positivity library that `conj43`,
`cyclic_point` and `og` draw on, and the general-cell dimer route. [`CHANGELOG.md`](CHANGELOG.md) records every addition.

## What "checked" means here

- **Frozen statements.** Each project has challenge files: its theorems, stated with the proofs left out.
- **The Comparator.** For each configuration, the Lean Comparator confirms that the solution proves exactly the frozen
  statement, replayed in Lean's kernel (and, where a project's README says so, in independent checkers), using only
  the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Conditional theorems.** Some theorems take hypotheses that stand for published results Lean does not construct
  here. Each project's README lists them and what they stand for. A formal proof of a conditional theorem is not a
  formal proof of the paper's unconditional statement.
- **Reading editions.** Each released paper has a public reading edition that sets every statement of the paper beside
  the frozen Lean statement that checks it, or the source it rests on, with figures drawn from Lean's output. The
  edition for `conj43` is at
  [learnedresponselabs.github.io/editions/clh/](https://learnedresponselabs.github.io/editions/clh/), and the one for
  `cyclic_point` at [learnedresponselabs.github.io/editions/cpf/](https://learnedresponselabs.github.io/editions/cpf/)
  (internal certification pending). The [Luce edition](https://learnedresponselabs.github.io/editions/luce/) presents all 58 numbered cycles statements, with explicit formal-coverage qualifications.

How the work is produced and reviewed is described on the program's
[About page](https://learnedresponselabs.github.io/about.html).

## Proved, conditional, or stated only

A kernel-checked statement says what its Lean text says. What it covers of a paper is set out in each project's
README, statement by statement; in short, with the middle column for results proved from hypotheses that stand for
results not proved in Lean (a statement's ordinary hypotheses do not count, so "none" there does not mean that every
result is formalized):

| Folder | Proved outright | Proved from stated hypotheses | Stated or defined only, or not formalized |
|---|---|---|---|
| `conj43/` | the combinatorial spine, the Hessian and convexity layers, the section 6 bounds and the partition-free sandwich, the window lemmas, loop deletion, the component reduction's combinatorics, and the 23 interface statements against Lean transcriptions of Galashin's definitions | the main theorem (`gal512_measurement_homeomorphism`, from hypotheses (H1) to (H4), which stand for published properties of Galashin's measurement map and twist), Theorem 1 and Corollary 16 in the ordinary necklace minors, and Lemma 37's measurement half (from Galashin's Proposition 4.10) | Lean constructs neither the measurement map, the curve, the twist nor the Grassmannian; the shift corollary's homeomorphism, the strand-diagram proof and the real-analytic corollary are not formalized |
| `cyclic_point/` | the rows marked "proved" in its README, among them the main theorem of the participation paper | the rows marked "proved under stated hypotheses" | the rows marked "proved in part", "not formalized as stated" or "not formalized", among them the boundary paper's main theorem |
| `luce/` | 8 numbered results of the cycles paper | 10 numbered results of the cycles paper, from Lean statements of other lemmas that remain unproved here; Proposition 9.2(b) | 39 numbered results of the cycles paper, and four of the total-variation note, are stated only; the note's Proposition 3.5 is not formalized |
| `laminar/` | the results its README lists, seven in full and parts of others | none | Theorems A, C and D as stated, Proposition 4.1, the results of Section 6 across a tiling, and Section 7 |
| `og/` | the algebraic and combinatorial statements its README lists, most of them parts of the paper statements they name | none | every geometric statement about the orthogonal Grassmannian: its strata and their closures, normality, poles and canonical forms |

## Building a project

Each folder pins its own toolchain and Mathlib revision, and its README gives the exact commands. For `conj43`, see
[*Reproducing the Lean check*](conj43/README.md#reproducing-the-lean-check); its Lean project is `conj43/lean/`. For
`cyclic_point`, see [*Build and check*](cyclic_point/README.md#build-and-check). For `laminar` and `og`, see
*Reproducing the Lean check* in each folder's README.

How the comparison configurations become runs:

- **`conj43`, `laminar`, `og` (Lean 4.36).** The Comparator ships with the toolchain as `lake comparator`, which reads
  one configuration per file. After the builds, run from the project's `lean/` directory, for each configuration
  file (`comparator/*.json` in `conj43`, `comparator_*.json` in the other two):
  `lake comparator --config FILE --paranoid`. Exit code 0 means accepted by Lean's kernel and the five other checkers
  bundled with the toolchain. Each README gives the loop and what to expect.
- **`cyclic_point` (Lean 4.33.0-rc1).** `python3 checks/check.py --toolchain ... --packages ... --tools ... --lock ...`
  exports and compares all 68 groups of `lean/comparator.json` with the default kernel and nanoda;
  [`cyclic_point/checks/README.md`](cyclic_point/checks/README.md) pins the Comparator, lean4export and nanoda
  revisions and states the checker's disk, memory and time limits.
- **`luce` (Lean 4.33.0-rc1).** `python3 checks/verify.py ...` does the same for its 10 groups;
  [`luce/VERIFYING.md`](luce/VERIFYING.md) gives the pinned tools and the full command.

## Licence and citation

Code is under Apache-2.0 (`LICENSE`); documentation and retained reports are under CC BY 4.0. Each project's
`RIGHTS.md` lists the sources it vendors: `conj43` includes four files of Per Alexandersson's LeanLGV (Apache-2.0), in
`conj43/lean/LGV/`, and `og` carries unchanged copies of them in `og/lean/LGV/`. Since 0.5.0, `conj43` (and since 0.6.0, `og`) fetches Mathlib through the PaperLib library, which its lockfile pins.

To cite a project, cite its paper and the archive DOI of the version you used; both are in the table above. Each archive holds
the whole repository at that version's tag. [10.5281/zenodo.25099103](https://doi.org/10.5281/zenodo.25099103) always resolves to
the latest version; version 0.6.2 is archived as [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) and
version 0.6.3 as [10.5281/zenodo.25242583](https://doi.org/10.5281/zenodo.25242583). Each version of `conj43` is also archived as the paper's source supplement: 0.1.0 as
[10.5281/zenodo.23676891](https://doi.org/10.5281/zenodo.23676891), 0.5.0 as
[10.5281/zenodo.25117389](https://doi.org/10.5281/zenodo.25117389), 0.6.1 as the supplement's version 2026-12-14, and
0.6.2 as its version 2026-12-15; [10.5281/zenodo.23676890](https://doi.org/10.5281/zenodo.23676890) resolves to its latest version.

For Luce, see [Reproducing the Lean checks](luce/VERIFYING.md).
