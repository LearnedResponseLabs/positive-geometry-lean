/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ChordCount
import OG.Transversal
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L1

theorem chordSet_card {N : ℕ} (t : Matching N) : (chordSet t).card = N := by
  rw [chordSet_image,Finset.card_image_of_injective]
  · apply transversal_card t
    intro x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,t.involutive x,not_lt]
    constructor
    · exact le_of_lt
    · intro hx
      exact lt_of_le_of_ne hx (t.noFixed x).symm
  · intro a b h
    exact Fin.ext (congrArg Prod.fst h)

theorem xing_le_choose {N : ℕ} (t : Matching N) : xing t ≤ N.choose 2 := by
  have hrow (c) (hc : c ∈ chordSet t) : (∑ d ∈ chordSet t, crossWeight c d) ≤ N-1 := by
    calc
      _ = ∑ d ∈ (chordSet t).erase c, crossWeight c d := by
        rw [← Finset.sum_erase_add _ _ hc,crossWeight_self,add_zero]
      _ ≤ ∑ _d ∈ (chordSet t).erase c, 1 := by
        apply Finset.sum_le_sum
        intro d _
        unfold crossWeight
        split_ifs <;> omega
      _ = N-1 := by simp [Finset.card_erase_of_mem hc,chordSet_card]
  have hh : doubleCross (chordSet t) ≤ N*(N-1) := by
    calc
      _ ≤ ∑ _c ∈ chordSet t, (N-1) := Finset.sum_le_sum hrow
      _ = _ := by simp [chordSet_card]
  rw [← xing_double t] at hh
  rw [Nat.choose_two_right]
  omega

end OG.L1
