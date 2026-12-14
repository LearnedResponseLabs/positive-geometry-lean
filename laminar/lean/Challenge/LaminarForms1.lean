/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsDefs
noncomputable section
open scoped Matrix
open Finset

/-! ## Statements (to be frozen in `Challenge/LaminarForms1.lean`) -/

namespace Laminar

variable {n k : ℕ}

/-- **The paper's formula** `eq:simplex` in dimension three: `Ω_T = |D|^3 / (D_0 D_1 D_2 D_3)`. -/
theorem simplexForm_three (y : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    simplexForm y x = |(homog y).det| ^ 3 / ∏ i, (homog (Function.update y i x)).det := by
  sorry

/-- **Barycentric form:** `Ω_T = 1 / (|D| ∏_i λ_i)` with `λ_i = D_i / D`. No hypothesis is needed: both sides are `0`
on a facet plane and for a degenerate simplex. -/
theorem simplexForm_eq_bary (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) :
    simplexForm y x =
      1 / (|(homog y).det| * ∏ i, ((homog (Function.update y i x)).det / (homog y).det)) := by
  sorry

/-- **Signed and unsigned:** the canonical function is the signed one times the orientation sign. -/
theorem simplexForm_eq_sign_mul (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) :
    simplexForm y x = (SignType.sign (homog y).det : ℝ) * signedForm y x := by
  sorry

/-- **Positive inside:** at a point whose barycentric coordinates are all positive. -/
theorem simplexForm_pos (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) : 0 < simplexForm y x := by
  sorry

/-- **The canonical function of a simplex does not depend on the order of its vertices.** -/
theorem simplexForm_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1))) (x : Fin k → ℝ) :
    simplexForm (y ∘ σ) x = simplexForm y x := by
  sorry

/-- **The signed function is alternating** in the order of the vertices. -/
theorem signedForm_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1))) (x : Fin k → ℝ) :
    signedForm (y ∘ σ) x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * signedForm y x := by
  sorry

/-- **A density:** under an affine bijection `A` of `ℝ^k` the canonical function transforms by `1 / |det A|`. -/
theorem simplexForm_affine (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) :
    simplexForm (A ∘ y) (A x) = simplexForm y x / |LinearMap.det A.linear.toLinearMap| := by
  sorry

/-- **Stellar subdivision, signed:** for any point `w`, the signed function of `y` is the sum of the signed functions
of the tuples with one vertex replaced by `w`, wherever every denominator is nonzero. Equivalently (with
`signedForm_perm`) the alternating sum over the `k + 2` points `y, w` of the signed functions omitting one point is
`0`. -/
theorem signedForm_stellar (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ)
    (hx : ∀ i, (homog (Function.update y i x)).det ≠ 0)
    (hwx : ∀ i l, l ≠ i → (homog (Function.update (Function.update y i w) l x)).det ≠ 0) :
    signedForm y x = ∑ i, signedForm (Function.update y i w) x := by
  sorry

/-- **Stellar subdivision at an interior point:** the canonical function of a simplex is the sum of those of its
cone triangulation from a point `w` inside it. -/
theorem simplexForm_stellar_interior (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hw : ∀ i, 0 < (homog (Function.update y i w)).det / (homog y).det)
    (hx : ∀ i, (homog (Function.update y i x)).det ≠ 0)
    (hwx : ∀ i l, l ≠ i → (homog (Function.update (Function.update y i w) l x)).det ≠ 0) :
    simplexForm y x = ∑ i, simplexForm (Function.update y i w) x := by
  sorry

/-- **The flip identity** (`rem:flips`, LTC-29: additivity over the two triangulations of a circuit): for `k + 2`
points in general position, the canonical functions of the simplices omitting a label of the positive side of the
dependence add up to those omitting a label of the negative side, at every point off the hyperplanes through `k` of
the points. -/
theorem circuit_flip (X : Config (k + 2) k) (hgp : GeneralPosition X) (x : Fin k → ℝ) (hx : Generic X x) :
    ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  sorry

/-- **The two sides give the two triangulations of the circuit:** a point of the hull off the hyperplanes through `k`
of the points lies in exactly one simplex omitting a label of the positive side, and in exactly one omitting a label
of the negative side. -/
theorem circuit_triangulation (X : Config (k + 2) k) (hgp : GeneralPosition X) (x : Fin k → ℝ) (hx : Generic X x)
    (hxX : x ∈ hull X) :
    (∃! j, j ∈ posSide X ∧ x ∈ convexHull ℝ (X '' {m | m ≠ j})) ∧
      ∃! j, j ∈ negSide X ∧ x ∈ convexHull ℝ (X '' {m | m ≠ j}) := by
  sorry

/-- **Clearing the facet factor:** off the plane of `F`, `l_F(x) Ω_{F ∪ a}(x)` is the residue function. -/
theorem residueFn_clear (F : Fin k → Fin k → ℝ) (a x : Fin k → ℝ)
    (hx : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F x)).det ≠ 0) :
    (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F x)).det * simplexForm (Fin.snoc (α := fun _ => Fin k → ℝ) F a) x =
      residueFn F a x := by
  sorry

/-- **The residue on a face** (`lem:residue`): at the point `Σ μ_i F_i` of the plane of `F`, an affine combination,
the residue function is `sgn(l_F(a)) / ∏ μ_i`, the canonical function of `F` in its barycentric chart with the sign
of the orientation that `F ∪ {a}` induces. -/
theorem residueFn_on_face (F : Fin k → Fin k → ℝ) (a : Fin k → ℝ) (μ : Fin k → ℝ) (hμ : ∑ i, μ i = 1) :
    residueFn F a (∑ i, μ i • F i) =
      (SignType.sign (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det : ℝ) / ∏ i, μ i := by
  sorry

/-- **Residues along a shared face cancel** (`prop:union`): for apexes on opposite sides of the plane of `F`. -/
theorem residueFn_cancel (F : Fin k → Fin k → ℝ) (a b : Fin k → ℝ) (μ : Fin k → ℝ) (hμ : ∑ i, μ i = 1)
    (hab : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F b)).det < 0) :
    residueFn F a (∑ i, μ i • F i) + residueFn F b (∑ i, μ i • F i) = 0 := by
  sorry

/-- **Five positive points** (`cor:positive` with `rem:flips`): the positive fill `{0, 1, 2, 4}, {0, 2, 3, 4}` and the
other triangulation `{1, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 3}` of the circuit have the same canonical function. -/
theorem positive_five_flip (X : Config 5 3) (hpos : AllPositive X) (x : Fin 3 → ℝ) (hx : Generic X x) :
    unionForm X (positiveTiles 1) x = unionForm X {{1, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 3}} x := by
  sorry

end Laminar

/-! ## Fixtures (theorems in the challenge) -/

namespace Laminar.FormsFixtures
open Laminar

/-- The lifted hexagon is in general position. -/
theorem hexLift_gp : GeneralPosition hexLift := by
  sorry

/-- `q` is inside the tile `{0, 1, 2, 5}`: a convex combination with positive weights `4/11, 1/11, 3/11, 3/11`. -/
theorem pocketPoint_inside :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • hexLift (![0, 1, 2, 5] i) = pocketPoint := by
  sorry

/-- **`rem:sign`, the three tiles:** the canonical functions of the tiles at `q`. -/
theorem pocket_tile_values :
    tileForm hexLift {0, 1, 2, 5} pocketPoint = 14641 / 288 ∧
      tileForm hexLift {0, 2, 4, 5} pocketPoint = -131769 / 4186 ∧
      tileForm hexLift {2, 3, 4, 5} pocketPoint = -1830125 / 82732 := by
  sorry

/-- **`rem:sign`:** `Ω_U` is negative at the point `q` inside a tile, so it is not positive on the union. -/
theorem pocket_union_negative :
    unionForm hexLift pocketTiles pocketPoint = -203817361 / 73771488 ∧
      unionForm hexLift pocketTiles pocketPoint < 0 := by
  sorry

end Laminar.FormsFixtures
