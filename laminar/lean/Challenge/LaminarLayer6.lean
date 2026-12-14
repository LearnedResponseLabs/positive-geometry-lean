/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionDefs

/-! # Laminar, layer 6 (first batch): the frozen statements (to be frozen in `Challenge/LaminarLayer6.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-! ## Separation and sections in general -/

/-- Layer 0's `Separable` (a linear part and a constant) is strict separation by an affine form. -/
theorem separable_iff_strictlySeparates (X : Config n k) (col : Fin n → Bool) :
    Separable X col ↔ ∃ h : (Fin k → ℝ) →ᵃ[ℝ] ℝ, StrictlySeparates X h col := by
  sorry

/-- The section of the hull of finitely many points by a hyperplane through none of them is the hull of the crossings
of the segments joining points on opposite sides. -/
theorem planeSection_eq_convexHull_crossings (X : Config n k) (S : Finset (Fin n)) (h : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∀ i ∈ S, h (X i) ≠ 0) :
    planeSection X S h =
      convexHull ℝ {q | ∃ a ∈ S, ∃ b ∈ S, 0 < h (X a) ∧ h (X b) < 0 ∧ q = crossPt h (X a) (X b)} := by
  sorry

/-- **`prop:sections`, last sentence (LTC-19).** For points in general and convex position in `ℝ³`, a colouring is
strictly separable iff no segment joining two points of one colour meets a triangle spanned by three points of the
other (Kirchberger's theorem with general position). -/
theorem separable_iff_no_segment_triangle (X : Config n 3) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (col : Fin n → Bool) :
    Separable X col ↔
      ¬ ∃ a b c d e : Fin n, a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ col a = col b ∧ col c = col d ∧ col d = col e ∧
        col a ≠ col c ∧ (segment ℝ (X a) (X b) ∩ convexHull ℝ {X c, X d, X e}).Nonempty := by
  sorry

/-! ## The section of a stacked fill by a plane separating a balanced colouring (`prop:sections`, LTC-19) -/

/-- The section of the hull is the convex hull of the crossings of the mixed tile edges. -/
theorem section_eq_convexHull_corners (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    planeSection X Finset.univ h = convexHull ℝ (sectionCorners X K col h) := by
  sorry

/-- The section is strictly convex: every corner is an extreme point. -/
theorem sectionCorners_extreme (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    sectionCorners X K col h ⊆ (planeSection X Finset.univ h).extremePoints ℝ := by
  sorry

/-- The section has `2n − 4` corners. -/
theorem sectionCorners_ncard (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) :
    (sectionCorners X K col h).ncard = 2 * n - 4 := by
  sorry

/-- Every tile meets the plane in the convex quadrilateral spanned by its four crossings. -/
theorem tile_section (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {col : Fin n → Bool} (hb : Balanced K col) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h col) {T : Finset (Fin n)} (hT : T ∈ K) :
    planeSection X T h = convexHull ℝ (tileCorners X T col h) ∧ (tileCorners X T col h).ncard = 4 ∧
      tileCorners X T col h ⊆ (planeSection X T h).extremePoints ℝ := by
  sorry

/-! ## Realizations (`prop:realizations`, LTC-22 and LTC-23), the first half -/

/-- **`prop:realizations`(b), the spine half (LTC-22).** The colouring of a spine is separable in every realization. -/
theorem spine_separable (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {a b : Fin n} (hab : IsSpine K a b) :
    Separable X fun i => decide (i = a ∨ i = b) := by
  sorry

/-- **The six-point lemma** (`prop:realizations`(c)). A stacking of six labels has a balanced colouring that is not
separable on them. -/
theorem six_point_blocked (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (hK : Stacking X S K) (hS : S.card = 6) :
    ∃ c : Fin n → Bool, Balanced K c ∧ ¬ SeparableOn X S c := by
  sorry

/-- **`prop:realizations`(c), last sentence (LTC-23).** For `n ≥ 6` no realization of a stacked fill has all its
balanced colourings separable. -/
theorem no_three_sections (X : Config n 3) (hn : 6 ≤ n) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) :
    ∃ c : Fin n → Bool, Balanced K c ∧ ¬ Separable X c := by
  sorry

end Laminar
