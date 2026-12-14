/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs

/-! # Laminar, layer 6 (batch 2c): the frozen statements (to be frozen in `Challenge/LaminarLayer6b3.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-! ## The third colouring -/

/-- The pointwise exclusive or of two balanced colourings of a stacked fill that are neither equal nor exchanged is
balanced: it is the third colouring, up to exchange. -/
theorem balanced_xor {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) {c₁ c₂ : Fin n → Bool}
    (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁) (hne' : c₂ ≠ fun i => !c₁ i) :
    Balanced K fun i => c₁ i ^^ c₂ i := by
  sorry

/-! ## Two sections at once (`prop:coexist`, LTC-25) -/

/-- **`prop:coexist` (LTC-25).** Two balanced colourings, neither equal nor exchanged, are separable in a common
realization iff the third colouring is thin: each of its monochromatic edges lies in at most two tiles. -/
theorem exists_realization_separable_pair_iff {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c₁ c₂ : Fin n → Bool} (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁)
    (hne' : c₂ ≠ fun i => !c₁ i) :
    (∃ X : Config n 3, Realizes X K ∧ Separable X c₁ ∧ Separable X c₂) ↔ Thin K fun i => c₁ i ^^ c₂ i := by
  sorry

/-! ## The fills that allow two sections (`prop:twosections`, the geometric half, LTC-31) -/

/-- **`prop:coexist`, second sentence; `prop:twosections`.** A stacked fill allows two sections at once iff some balanced
colouring is thin. -/
theorem twoSections_iff_exists_thin {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    TwoSections K ↔ ∃ c, Balanced K c ∧ Thin K c := by
  sorry

/-- **`prop:twosections`, the count (LTC-31).** Up to relabelling, the fills of `n ≥ 6` labels that allow two sections at
once number one for `n = 6` and `2^(n−7) + 2^(⌊(n−5)/2⌋−1)` for `n ≥ 7`. -/
theorem twoSections_fill_classes_ncard (hn : 6 ≤ n) :
    (fillClasses n fun K => TwoSections K).ncard = if n = 6 then 1 else 2 ^ (n - 7) + 2 ^ ((n - 5) / 2 - 1) := by
  sorry

/-- **`prop:twosections`, last sentence (LTC-31).** For `n ≥ 6`, in a fill that allows two sections, two pairs of
colourings are separable at once if it is a book (has a spine) and one pair otherwise. Counted here as ordered pairs of
labelled balanced colourings, neither equal nor exchanged: eight for each pair of colourings up to exchange. -/
theorem separable_pairs_ncard (hn : 6 ≤ n) {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) :
    ((∃ a b, IsSpine K a b) →
        {p : (Fin n → Bool) × (Fin n → Bool) | Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
          p.2 ≠ (fun i => !p.1 i) ∧ ∃ X : Config n 3, Realizes X K ∧ Separable X p.1 ∧ Separable X p.2}.ncard = 16) ∧
      ((¬ ∃ a b, IsSpine K a b) →
        {p : (Fin n → Bool) × (Fin n → Bool) | Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
          p.2 ≠ (fun i => !p.1 i) ∧ ∃ X : Config n 3, Realizes X K ∧ Separable X p.1 ∧ Separable X p.2}.ncard = 8) := by
  sorry

/-! ## Paths to a section (`prop:realizations`(a), the path clause, LTC-21) -/

/-- **`prop:realizations`(a), the path clause (LTC-21).** Every realization is joined to a realization in which a given
balanced colouring is separable by a path along which the fill persists: the tiles and the hull facets keep the signs
of their orientations, while other quadruples may pass through coplanar positions. -/
theorem exists_path_to_separable {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) {X : Config n 3} (hX : Realizes X K) :
    ∃ γ : ℝ → Config n 3, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = X ∧ Realizes (γ 1) K ∧ Separable (γ 1) c ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, FillPersists K X (γ t) := by
  sorry

end Laminar
