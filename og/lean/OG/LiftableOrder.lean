/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Necklace
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem liftable_order {N : ℕ} (t : Matching N) (i : Fin (2*N)) (h : liftable t i) :
    before i (next i) (t.partner (next i)) ∧ before i (t.partner (next i)) (t.partner i) := by
  have hnot := liftable_not_paired t i h
  have hpn : t.partner (next i) ≠ i := by
    intro he
    apply hnot
    have hh := congrArg t.partner he
    simpa only [t.involutive (next i)] using hh.symm
  have hab : t.partner i ≠ t.partner (next i) := fun he => next_ne i (t.involutive.injective he).symm
  have ha := (t.partner i).isLt
  have hb := (t.partner (next i)).isLt
  have hi := i.isLt
  have hq := (next i).isLt
  have hn1 := t.noFixed i
  have hn2 := t.noFixed (next i)
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  have hC : Raw.stateC t.encode i.val = false := by
    have hh := h
    simp only [liftable, Raw.liftable, Bool.and_eq_true] at hh
    simpa using hh.1
  have hX : Raw.crosses (i.val,(t.partner i).val)
      ((next i).val,(t.partner (next i)).val) = false := by
    have hh := h
    simp only [liftable, Raw.liftable, Raw.stateB, hC] at hh
    simp only [encode_length, encode_get, hg] at hh
    simpa only [Bool.not_false, Bool.true_and, Bool.not_eq_true', next] using hh
  have hX' := hX
  simp [Raw.crosses, min_def, max_def] at hX'
  unfold before
  rw [step_formula i.isLt (next i).isLt, step_formula i.isLt (t.partner (next i)).isLt,
    step_formula i.isLt (t.partner i).isLt]
  have hn1v : (t.partner i).val ≠ i.val := fun he => hn1 (Fin.ext he)
  have hn2v : (t.partner (next i)).val ≠ (next i).val := fun he => hn2 (Fin.ext he)
  have hnotv : (t.partner i).val ≠ (next i).val := fun he => hnot (Fin.ext he)
  have hpnv : (t.partner (next i)).val ≠ i.val := fun he => hpn (Fin.ext he)
  have habv : (t.partner i).val ≠ (t.partner (next i)).val := fun he => hab (Fin.ext he)
  have hv := next_val i
  split_ifs at * <;> omega
end OG.L1
