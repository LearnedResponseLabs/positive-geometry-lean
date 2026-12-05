-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section10
import LuceCycles.Tier2.FiniteLaw
import LuceCycles.Tier2.Orbit

open Equiv Equiv.Perm

namespace LuceCycles.Tier2

theorem deadline_switch {n : ℕ} (b part rows : Fin n → ℕ) (G : PartialGraph n)
    {h₁ h₂ : Fin n} (h₁₂ : h₁ ≠ h₂) (hfree₁ : FreeLabel G h₁)
    (hfree₂ : FreeLabel G h₂) (hrow : rows h₁ = rows h₂)
    (hdeadline : ∀ j, part j = rows h₁ → FreeSlot G j →
      index j ≤ b h₁ ∧ index j ≤ b h₂)
    (hS : (deadlineCompletions b part rows G).Nonempty) :
    chance (ProbabilityTheory.uniformOn (deadlineCompletions b part rows G))
      {π | π.SameCycle h₁ h₂} = 1 / 2 := by
  let f : Perm (Fin n) → Perm (Fin n) := fun π => π * swap h₁ h₂
  have hf : Function.Involutive f := fun π => by simp [f, mul_assoc]
  apply chance_uniform_half hS f hf
  · intro π hπ
    rcases hπ with ⟨hG, hdead, hpart⟩
    have hp₁ : part (π h₁) = rows h₁ := congrFun hpart h₁
    have hp₂ : part (π h₂) = rows h₂ := congrFun hpart h₂
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hi₁ : i ≠ h₁ := by rintro rfl; rw [hfree₁] at hij; cases hij
      have hi₂ : i ≠ h₂ := by rintro rfl; rw [hfree₂] at hij; cases hij
      simpa [f, mul_apply, swap_apply_of_ne_of_ne hi₁ hi₂] using hG i j hij
    · intro i
      by_cases hi₁ : i = h₁
      · subst i
        simpa [f, mul_apply] using (hdeadline (π h₂) (hp₂.trans hrow.symm)
          (image_freeSlot hG hfree₂)).1
      by_cases hi₂ : i = h₂
      · subst i
        simpa [f, mul_apply] using (hdeadline (π h₁) hp₁ (image_freeSlot hG hfree₁)).2
      simpa [f, mul_apply, swap_apply_of_ne_of_ne hi₁ hi₂] using hdead i
    · funext i
      by_cases hi₁ : i = h₁
      · subst i
        simpa [allottedPart, f, mul_apply] using hp₂.trans hrow.symm
      by_cases hi₂ : i = h₂
      · subst i
        simpa [allottedPart, f, mul_apply] using hp₁.trans hrow
      simpa [allottedPart, f, mul_apply, swap_apply_of_ne_of_ne hi₁ hi₂] using congrFun hpart i
  · intro π _
    exact swap_mul_right_sameCycle π h₁₂

theorem exact_switch : LuceCycles.Statements.lem_switch := by
  intro n b part rows G fixed h₁ h₂ observed S hS _ hfree₁ hfree₂ hdistinct hrow hdeadline
  have h₁₂ : h₁ ≠ h₂ := fun h => hdistinct (Or.inl (h ▸ Relation.ReflTransGen.refl))
  exact deadline_switch b part rows observed h₁₂ hfree₁ hfree₂ hrow hdeadline hS

end LuceCycles.Tier2
