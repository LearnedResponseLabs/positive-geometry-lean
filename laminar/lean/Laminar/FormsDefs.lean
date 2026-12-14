/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

/-! # Laminar, canonical forms layer 1: definitions (to be frozen in `Laminar/FormsDefs.lean`)

Canonical functions of simplices in the affine chart `ℝ^k ⊂ ℙ^k`: the density of the canonical form of a
`k`-simplex with respect to `d^k x`. Points are rows, as in layer 0's `homog`: row `i` of `homog y` is `(1, y i)`,
`D = det (homog y)`, and `D_i(x)` is the determinant with `y i` replaced by `x`, so that the barycentric coordinates
are `λ_i = D_i / D`. Lean's `x / 0 = 0` makes every function below `0` on a facet plane and for a degenerate simplex;
the statements say where they hold. -/

noncomputable section
open scoped Matrix
open Finset

namespace Laminar

variable {n k : ℕ}

/-- The orientation-signed simplex function of `k + 1` points of `ℝ^k`: `D^k / ∏_i D_i(x)`. It is alternating in the
order of the points (`signedForm_perm`). -/
def signedForm (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  (homog y).det ^ k / ∏ i, (homog (Function.update y i x)).det

/-- The canonical function of the simplex with vertices `y`: `D^(k+1) / (|D| ∏_i D_i(x))`, which is
`1 / (|D| ∏_i λ_i(x))` (`simplexForm_eq_bary`), positive inside the simplex and independent of the order of the
vertices. In dimension three it is the paper's `|D|^3 / (D_0 D_1 D_2 D_3)` (`eq:simplex`, `simplexForm_three`). -/
def simplexForm (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  (homog y).det ^ (k + 1) / (|(homog y).det| * ∏ i, (homog (Function.update y i x)).det)

/-- The canonical function of the tile `t` of a configuration: that of its labels in increasing order, and `0` unless
`t` has `k + 1` labels. -/
def tileForm (X : Config n k) (t : Finset (Fin n)) (x : Fin k → ℝ) : ℝ :=
  if h : t.card = k + 1 then simplexForm (X ∘ t.orderEmbOfFin h) x else 0

/-- The paper's `Ω_U = Σ_T Ω_T` for a set of tiles `T` (`prop:union`). -/
def unionForm (X : Config n k) (T : Finset (Finset (Fin n))) (x : Fin k → ℝ) : ℝ :=
  ∑ t ∈ T, tileForm X t x

/-- `x` lies on no hyperplane through `k` distinct labelled points: the homogeneous determinant of any `k` distinct
labelled points followed by `x` is nonzero. -/
def Generic (X : Config n k) (x : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → Fin n, Function.Injective s →
    (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (X ∘ s) x)).det ≠ 0

/-- The residue function of the simplex `F ∪ {a}` along the plane of its facet `F` (`lem:residue`): its canonical
function times `l_F(x) = D(F, x)`, with that factor cancelled, `D^(k+1) / (|D| ∏_{i<k} D_i(x))` where
`D = D(F, a) = l_F(a)` (`residueFn_clear`). -/
def residueFn (F : Fin k → Fin k → ℝ) (a x : Fin k → ℝ) : ℝ :=
  (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det ^ (k + 1) /
    (|(homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det| *
      ∏ i : Fin k, (homog (Function.update (Fin.snoc (α := fun _ => Fin k → ℝ) F a) i.castSucc x)).det)

end Laminar

namespace Laminar.FormsFixtures
open Laminar

/-- The hexagon `(1, 0), (1/2, 1), (-1/2, 1), (-1, 0), (-1/2, -1), (1/2, -1)` lifted by the heights `1, 3, 1, 4, 1, 5`
(the paper's Figure 1; labels 0 to 5 for its 1 to 6). -/
def hexLift : Config 6 3 :=
  ![![1, 0, 1], ![1/2, 1, 3], ![-1/2, 1, 1], ![-1, 0, 4], ![-1/2, -1, 1], ![1/2, -1, 5]]

/-- The tiling `1236, 1356, 3456` of Figure 1, labels from 0. -/
def pocketTiles : Finset (Finset (Fin 6)) := {{0, 1, 2, 5}, {0, 2, 4, 5}, {2, 3, 4, 5}}

/-- The point `q = (4 v_1 + v_2 + 3 v_3 + 3 v_6) / 11` of `rem:sign`. -/
def pocketPoint : Fin 3 → ℝ := ![9/22, 1/11, 25/11]

end Laminar.FormsFixtures

