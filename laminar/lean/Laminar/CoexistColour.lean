/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs
import Laminar.ColourRestriction

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- Two distinct pairings of four labels have a balanced exclusive or. -/
lemma coexist_xor_tile {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (hne : ¬ ∀ i ∈ T, c₂ i = c₁ i)
    (hne' : ¬ ∀ i ∈ T, c₂ i = !c₁ i) :
    (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2 := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hT
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp] at hne hne'
  cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h1c : c₁ c <;> cases h1d : c₁ d <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]
  all_goals
    cases h2a : c₂ a <;> cases h2b : c₂ b <;> cases h2c : c₂ c <;> cases h2d : c₂ d <;>
      simp_all

theorem balanced_xor {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) {c₁ c₂ : Fin n → Bool}
    (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁) (hne' : c₂ ≠ fun i => !c₁ i) :
    Balanced K fun i => c₁ i ^^ c₂ i := by
  intro T hT
  apply coexist_xor_tile (hK.tile_card T hT) (h₁ T hT) (h₂ T hT)
  · intro he
    exact hne (funext fun i => hK.colour_determined h₂ h₁ hT he i (Finset.mem_univ i))
  · intro he
    exact hne' (funext fun i => hK.colour_determined h₂ (balanced_not hK h₁) hT he i (Finset.mem_univ i))

/-- The four pairs of Boolean values occur exactly once on every tile. -/
lemma coexist_pair_fiber_card {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    (s t : Bool) : (T.filter fun i => c₁ i = s ∧ c₂ i = t).card = 1 := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hT
  cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h1c : c₁ c <;> cases h1d : c₁ d <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]
  all_goals
    cases h2a : c₂ a <;> cases h2b : c₂ b <;> cases h2c : c₂ c <;> cases h2d : c₂ d <;>
      simp_all [Finset.filter_insert, Finset.filter_singleton]
  all_goals cases s <;> cases t <;> simp_all

lemma coexist_pair_injective {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T)
    (he₁ : c₁ a = c₁ b) (he₂ : c₂ a = c₂ b) : a = b := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (coexist_pair_fiber_card hT h₁ h₂ h₃ (c₁ b) (c₂ b))
  have ha' : a ∈ T.filter fun i => c₁ i = c₁ b ∧ c₂ i = c₂ b :=
    Finset.mem_filter.mpr ⟨ha, he₁, he₂⟩
  have hb' : b ∈ T.filter fun i => c₁ i = c₁ b ∧ c₂ i = c₂ b :=
    Finset.mem_filter.mpr ⟨hb, rfl, rfl⟩
  rw [hq, Finset.mem_singleton] at ha' hb'
  exact ha'.trans hb'.symm

end Laminar
