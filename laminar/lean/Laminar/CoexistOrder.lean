/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistEdges
import Laminar.CoexistPlacement

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- Positive precisely when the ratio of the second absolute affine value to the
first increases from `x` to `y`. No division is needed. -/
def coexistRatioDiff (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  |g₁ x| * |g₂ y| - |g₂ x| * |g₁ y|

lemma coexistRatioDiff_swap (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin 3 → ℝ) :
    coexistRatioDiff g₁ g₂ y x = -coexistRatioDiff g₁ g₂ x y := by
  dsimp [coexistRatioDiff]
  ring

lemma coexistRatioDiff_neg_left (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin 3 → ℝ) :
    coexistRatioDiff (-g₁) g₂ x y = coexistRatioDiff g₁ g₂ x y := by
  simp [coexistRatioDiff, AffineMap.coe_neg]

lemma coexistRatioDiff_neg_right (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin 3 → ℝ) :
    coexistRatioDiff g₁ (-g₂) x y = coexistRatioDiff g₁ g₂ x y := by
  simp [coexistRatioDiff, AffineMap.coe_neg]

/-- An arbitrary strict direction for each unordered pair. Transitivity is not
required: the construction only prescribes orders on individual edges. -/
def CoexistOrder (R : Fin n → Fin n → Prop) : Prop :=
  ∀ a b, a ≠ b → (R a b ↔ ¬R b a)

def coexistSetOrder (R : Fin n → Fin n → Prop) (b c : Fin n) : Fin n → Fin n → Prop :=
  fun x y => if x = c ∧ y = b then True else if x = b ∧ y = c then False else R x y

lemma coexistSetOrder_order {R : Fin n → Fin n → Prop} (hR : CoexistOrder R)
    {b c : Fin n} (hbc : b ≠ c) : CoexistOrder (coexistSetOrder R b c) := by
  intro x y hxy
  by_cases h₁ : x = c ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [coexistSetOrder, hbc, hbc.symm]
  by_cases h₂ : x = b ∧ y = c
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [coexistSetOrder, hbc, hbc.symm]
  have h₃ : ¬ (y = c ∧ x = b) := fun hh => h₂ hh.symm
  have h₄ : ¬ (y = b ∧ x = c) := fun hh => h₁ hh.symm
  simpa only [coexistSetOrder, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄]
    using hR x y hxy

lemma coexistSetOrder_forward (R : Fin n → Fin n → Prop) (b c : Fin n) :
    coexistSetOrder R b c c b := by simp [coexistSetOrder]

lemma coexistSetOrder_reverse (R : Fin n → Fin n → Prop) {b c : Fin n} (hbc : b ≠ c) :
    ¬coexistSetOrder R b c b c := by simp [coexistSetOrder, hbc, hbc.symm]

def CoexistOrdersMatch (K : Finset (Finset (Fin n))) (c₁ c₂ : Fin n → Bool)
    (X : Config n 3) (g₁ g₂ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ a b : Fin n, a ≠ b → (c₁ a ^^ c₂ a) = (c₁ b ^^ c₂ b) →
    (K.filter fun T => a ∈ T ∧ b ∈ T).card = 1 →
      (0 < coexistRatioDiff g₁ g₂ (X a) (X b) ↔ R a b)

lemma coexist_xor_edge_mixed {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (he : (c₁ a ^^ c₂ a) = (c₁ b ^^ c₂ b)) : c₁ a ≠ c₁ b ∧ c₂ a ≠ c₂ b := by
  have hi := coexist_pair_injective hT h₁ h₂ h₃ ha hb
  constructor
  · intro he₁
    have he₂ : c₂ a = c₂ b := by
      rw [he₁] at he
      cases c₁ b <;> simpa using he
    exact hab (hi he₁ he₂)
  · intro he₂
    have he₁ : c₁ a = c₁ b := by
      rw [he₂] at he
      cases c₂ b <;> simpa using he
    exact hab (hi he₁ he₂)

end Laminar
