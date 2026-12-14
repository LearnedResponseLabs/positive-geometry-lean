# positive-geometry-lean

Lean 4 formalizations from [Learned Response Labs](https://learnedresponselabs.github.io), an independent research
program in positive geometry. Each folder is one project: a self-contained Lean
project (with Mathlib) that accompanies a paper, with frozen statement files and the configurations that check the
proofs against them. The papers' results are proof candidates pending external review.

## Projects

| Folder | Paper | What is formalized | Version |
|---|---|---|---|
| [`conj43/`](conj43/) | *Galashin's Conjecture 4.3 via a convex gradient* ([10.5281/zenodo.23676807](https://doi.org/10.5281/zenodo.23676807)) | 133 frozen statements, all proved, on Lean 4.36: the combinatorial and analytic steps of the argument, the sharp convexity bounds of its section 6 with the partition-free sandwich and its sharpness on the triangle, the paper's lemmas of the window induction and the component reduction, an interface with Lean transcriptions of Galashin's definitions, and the main theorem in a conditional form | 0.5.0, 2026-12-12; its source supplement is [10.5281/zenodo.25117389](https://doi.org/10.5281/zenodo.25117389) (version 0.1.0: [10.5281/zenodo.23676891](https://doi.org/10.5281/zenodo.23676891)) |
| [`cyclic_point/`](cyclic_point/) | *The regular cyclic point maximizes Plücker participation on the positive Grassmannian* ([10.5281/zenodo.25026343](https://doi.org/10.5281/zenodo.25026343)), and a companion paper on collision cells, to follow | 193 theorem names in 68 comparison configurations, all proved: the conclusions listed in the paper's appendix | 0.2.0, 2026-11-24; archived as [10.5281/zenodo.25099104](https://doi.org/10.5281/zenodo.25099104) |
| [`luce/`](luce/) | *Cycles of Luce Permutations Along a Temperature Path* ([10.5281/zenodo.24910727](https://doi.org/10.5281/zenodo.24910727)) and *Total Variation and Excedances of Luce Permutations Along a Temperature Path* | 62 Lean statement definitions; 18 full cycles statements proved (8 outright, 10 from stated premises), plus Proposition 9.2(b); 61 verification roots in 10 dual-kernel groups | 0.4.0, 2026-12-05; archived as [10.5281/zenodo.25107936](https://doi.org/10.5281/zenodo.25107936) |
| [`laminar/`](laminar/) | *Laminar Split Tilings: Canonical Forms, Fisher Fibers and Weighted Santaló Points*, to follow | 262 frozen statements in 22 comparison configurations, all proved, on Lean 4.36; they state Propositions 4.2, 4.3, 7.4, 7.5 and 7.10, Corollary 7.6 and Proposition 7.9 (b) in full, and parts of further results | 0.6.0, 2026-12-14; archived as [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) |
| [`og/`](og/) | *Matching Strata and Integral Models of the Orthogonal Grassmannian* and *Canonical Forms and Deck Models for the Positive Orthogonal Grassmannian*, to follow | 105 frozen statements in 7 comparison configurations, all proved, on Lean 4.36: matching-order combinatorics, the standard chart's trace splitting in odd characteristic, and the staircase calculations | 0.6.0, 2026-12-14; archived as [10.5281/zenodo.25213123](https://doi.org/10.5281/zenodo.25213123) |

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

## Building a project

Each folder pins its own toolchain and Mathlib revision, and its README gives the exact commands. For `conj43`, see
[*Reproducing the Lean check*](conj43/README.md#reproducing-the-lean-check); its Lean project is `conj43/lean/`. For
`cyclic_point`, see [*Build and check*](cyclic_point/README.md#build-and-check). For `laminar` and `og`, see
*Reproducing the Lean check* in each folder's README.

## Licence and citation

Code is under Apache-2.0 (`LICENSE`); documentation and retained reports are under CC BY 4.0. Each project's
`RIGHTS.md` lists the sources it vendors: `conj43` includes four files of Per Alexandersson's LeanLGV (Apache-2.0), in
`conj43/lean/LGV/`, and `og` carries unchanged copies of them in `og/lean/LGV/`. Since 0.5.0, `conj43` (and since 0.6.0, `og`) fetches Mathlib through the PaperLib library, which its lockfile pins.

To cite a project, cite its paper and the archive DOI of the version you used; both are in the table above. Each archive holds
the whole repository at that version's tag. [10.5281/zenodo.25099103](https://doi.org/10.5281/zenodo.25099103) always resolves to
the latest version. Each version of `conj43` is also archived as the paper's source supplement: 0.1.0 as
[10.5281/zenodo.23676891](https://doi.org/10.5281/zenodo.23676891), 0.5.0 as
[10.5281/zenodo.25117389](https://doi.org/10.5281/zenodo.25117389).

For Luce, see [Reproducing the Lean checks](luce/VERIFYING.md).
