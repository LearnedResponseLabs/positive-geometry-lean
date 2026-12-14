/- SPDX-License-Identifier: Apache-2.0 -/
import OG.LiftableExists
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem adjacent_no_cross {N : ℕ} (i u v : Fin (2*N)) : ¬ crosses i (next i) u v := by
  have hi := i.isLt; have hu := u.isLt; have hv := v.isLt
  have hn := next_val i
  simp only [crosses,Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs at * <;> omega

theorem crosses_swap_left {N : ℕ} (a b c d : Fin (2*N)) :
    crosses a b c d ↔ crosses b a c d := by
  simp only [crosses,Raw.crosses,min_comm a.val b.val,max_comm a.val b.val]

theorem connected_not_paired {N : ℕ} (hN : 2 ≤ N) (t : Matching N)
    (hc : CrossingConnected t) (i : Fin (2*N)) : t.partner i ≠ next i := by
  intro he
  have hq : t.partner (next i) = i := by rw [← he,t.involutive]
  have hr (v) (hv : CrossingReach t i v) : v = i ∨ v = next i := by
    induction hv with
    | refl => exact Or.inl rfl
    | @tail v w _ hstep ih =>
      rcases ih with hv | hv
      · subst v
        rcases hstep with h | h
        · rw [he] at h; exact Or.inr h.symm
        · rw [he] at h; exact False.elim (adjacent_no_cross i w (t.partner w) h)
      · subst v
        rcases hstep with h | h
        · rw [hq] at h; exact Or.inl h.symm
        · rw [hq,crosses_swap_left] at h
          exact False.elim (adjacent_no_cross i w (t.partner w) h)
  rcases hr (next (next i)) (hc i (next (next i))) with h | h
  · exact next_next_ne hN i h
  · exact next_ne (next i) h

theorem liftable_distance_lt {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    Raw.step (2*N) (next i).val (t.partner (next i)).val <
      Raw.step (2*N) i.val (t.partner i).val := by
  have ho := liftable_order t i hi
  unfold before at ho
  rw [step_formula i.isLt (next i).isLt,step_formula i.isLt (t.partner (next i)).isLt,
    step_formula i.isLt (t.partner i).isLt] at ho
  rw [step_formula i.isLt (t.partner i).isLt,
    step_formula (next i).isLt (t.partner (next i)).isLt]
  have hp := i.isLt; have hq := (next i).isLt
  have ha := (t.partner i).isLt; have hb := (t.partner (next i)).isLt
  have hv := next_val i
  split_ifs at * <;> omega

end OG.L1
namespace OG
open L1

theorem adjacent_crossing {N : ℕ} (t : Matching N) (hN : 2 ≤ N)
    (hc : CrossingConnected t) : ∃ i, stateB t i := by
  by_contra hn
  push Not at hn
  have hA (i : Fin (2*N)) : liftable t i := by
    have hp := connected_not_paired hN t hc i
    have hC : Raw.stateC t.encode i.val = false := by
      simpa only [Raw.stateC,encode_length,encode_get,beq_eq_false_iff_ne,ne_eq,← Fin.val_inj,next] using hp
    have hB : Raw.stateB t.encode i.val = false := by
      have hh := hn i
      simpa only [stateB,Bool.not_eq_true] using hh
    simp [liftable,Raw.liftable,hC,hB]
  let f : Fin (2*N) → ℕ := fun i => Raw.step (2*N) i.val (t.partner i).val
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f
    (show (Finset.univ : Finset (Fin (2*N))).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hle := hi (next i) (Finset.mem_univ _)
  have hlt := liftable_distance_lt t i (hA i)
  exact Nat.not_lt_of_ge hle hlt

end OG
#print axioms OG.adjacent_crossing
