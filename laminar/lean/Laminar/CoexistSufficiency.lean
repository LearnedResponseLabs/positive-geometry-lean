/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistStep

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma coexist_data {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : TetStack S K)
    {c₁ c₂ : Fin n → Bool} (h₁ : Balanced K c₁) (h₂ : Balanced K c₂)
    (h₃ : Balanced K fun i => c₁ i ^^ c₂ i) (hthin : Thin K fun i => c₁ i ^^ c₂ i)
    {R : Fin n → Fin n → Prop} (hR : CoexistOrder R) : CoexistData S K c₁ c₂ R := by
  induction hK generalizing c₁ c₂ R with
  | @tile T hT =>
    exact coexist_tile_data hT (h₁ T (Finset.mem_singleton_self _))
      (h₂ T (Finset.mem_singleton_self _)) (h₃ T (Finset.mem_singleton_self _)) hR
  | @stack S F K p h hp hF hu ih =>
    apply coexist_stack_data h hp hF hu h₁ h₂ h₃ hthin ?_ hR
    intro R hR
    exact ih (balanced_insert_iff.mp h₁).1 (balanced_insert_iff.mp h₂).1
      (balanced_insert_iff.mp h₃).1 (coexist_thin_subset hthin (Finset.subset_insert _ _)) hR

/-- The sufficiency direction of the frozen coexistence criterion. -/
theorem exists_realization_separable_pair_of_thin {K : Finset (Finset (Fin n))}
    (hK : TetStack Finset.univ K) {c₁ c₂ : Fin n → Bool}
    (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁) (hne' : c₂ ≠ fun i => !c₁ i)
    (hthin : Thin K fun i => c₁ i ^^ c₂ i) :
    ∃ X : Config n 3, Realizes X K ∧ Separable X c₁ ∧ Separable X c₂ := by
  have hR : CoexistOrder (fun a b : Fin n => a < b) := by
    intro a b hab
    constructor
    · exact fun hh => not_lt_of_ge hh.le
    · intro hh
      have hle := le_of_not_gt hh
      exact lt_of_le_of_ne hle hab
  obtain ⟨X, g₁, g₂, hgp, hstack, hs₁, hs₂, _⟩ :=
    coexist_data hK h₁ h₂ (balanced_xor hK h₁ h₂ hne hne') hthin hR
  exact ⟨X, ⟨hgp, hstack⟩,
    (separable_iff_strictlySeparates X c₁).mpr ⟨g₁, fun i => hs₁ i (Finset.mem_univ _)⟩,
    (separable_iff_strictlySeparates X c₂).mpr ⟨g₂, fun i => hs₂ i (Finset.mem_univ _)⟩⟩

end Laminar
