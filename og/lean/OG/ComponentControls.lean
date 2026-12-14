/- SPDX-License-Identifier: Apache-2.0 -/
import OG.LoweringComponents
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem reach_no_cross {N : ℕ} (t : Matching N)
    (hn : ∀ a b, ¬ crosses a (t.partner a) b (t.partner b)) (a b : Fin (2*N)) :
    CrossingReach t a b ↔ b = a ∨ b = t.partner a := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail v w _ hs ih =>
      have he : t.partner v = w := hs.resolve_right (hn v w)
      rcases ih with hv | hv
      · rw [hv] at he; exact Or.inr he.symm
      · rw [hv,t.involutive] at he; exact Or.inl he.symm
  · rintro (h | h)
    · rw [h]; exact Relation.ReflTransGen.refl
    · rw [h]; exact Relation.ReflTransGen.single (Or.inl rfl)

theorem lower_two_reach (a b : Fin 4) :
    CrossingReach (exchange (top 2) (0 : Fin 4)) a b ↔
      b = a ∨ b = (exchange (top 2) (0 : Fin 4)).partner a := by
  apply reach_no_cross
  intro a b
  fin_cases a <;> fin_cases b <;> unfold crosses <;> decide +kernel

end OG.L1
namespace OG
open L1

theorem adjacent_rank_one_control : CrossingConnected (top 1) ∧ ∀ i : Fin 2, ¬ stateB (top 1) i := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · exact Relation.ReflTransGen.single (Or.inl rfl)
    · exact Relation.ReflTransGen.refl
  · intro i; fin_cases i <;> unfold stateB <;> decide +kernel

theorem lowering_split_control : componentCount (exchange (top 2) (0 : Fin 4)) = 2 := by
  classical
  unfold componentCount component
  simp only [lower_two_reach]
  decide +kernel

end OG
#print axioms OG.adjacent_rank_one_control
#print axioms OG.lowering_split_control
