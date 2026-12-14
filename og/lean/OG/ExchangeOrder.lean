/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ExchangeCount
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem matching_eq {N : ℕ} {s t : Matching N} (h : s.partner = t.partner) : s = t := by
  cases s
  cases t
  cases h
  rfl


theorem stateB_iff_order {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    stateB t i ↔ before i (next i) (t.partner i) ∧
      before i (t.partner i) (t.partner (next i)) := by
  have hi := i.isLt
  have hq := (next i).isLt
  have ha := (t.partner i).isLt
  have hb := (t.partner (next i)).isLt
  have hna : (t.partner i).val ≠ i.val := fun h => t.noFixed i (Fin.ext h)
  have hnb : (t.partner (next i)).val ≠ (next i).val := fun h => t.noFixed (next i) (Fin.ext h)
  have hab : (t.partner i).val ≠ (t.partner (next i)).val := by
    intro h
    exact next_ne i (t.involutive.injective (Fin.ext h)).symm
  have hinv : (t.partner i).val = (next i).val ↔ (t.partner (next i)).val = i.val := by
    constructor <;> intro h
    · have h' := congrArg t.partner (Fin.ext h)
      simpa only [t.involutive i, t.involutive (next i)] using congrArg Fin.val h'.symm
    · have h' := congrArg t.partner (Fin.ext h)
      simpa only [t.involutive i, t.involutive (next i)] using congrArg Fin.val h'.symm
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  simp only [stateB, Raw.stateB, Raw.stateC, encode_length, encode_get, hg,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  change (_ ∧ Raw.crosses (i.val,(t.partner i).val) ((next i).val,(t.partner (next i)).val) = true) ↔ _
  simp only [Raw.crosses,min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,before]
  rw [step_formula i.isLt (next i).isLt, step_formula i.isLt (t.partner i).isLt,
    step_formula i.isLt (t.partner (next i)).isLt]
  have hv := next_val i
  change (t.partner i).val ≠ (next i).val ∧ _ ↔ _
  split_ifs at * <;> omega

theorem liftable_iff_order {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    liftable t i ↔ before i (next i) (t.partner (next i)) ∧
      before i (t.partner (next i)) (t.partner i) := by
  constructor
  · exact liftable_order t i
  · intro h
    have hb : ¬ stateB t i := by rw [stateB_iff_order]; unfold before at *; omega
    have hc : ¬ stateC t i := by
      intro hc
      have he : t.partner i = next i := by
        simpa only [stateC,Raw.stateC,encode_length,encode_get,beq_iff_eq,← Fin.val_inj,next] using hc
      rw [he] at h
      unfold before at h
      omega
    simp only [liftable,Raw.liftable,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨by simpa only [stateC,Bool.not_eq_true] using hc,
      by simpa only [stateB,Bool.not_eq_true] using hb⟩

theorem exchange_involutive {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    exchange (exchange t i) i = t := by
  have h : (exchange (exchange t i) i).partner = t.partner := by
    funext v
    simp only [exchange,Equiv.swap_apply_self]
  exact matching_eq h

theorem liftable_exchange_iff {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    liftable t i ↔ stateB (exchange t i) i := by
  constructor
  · intro hi
    rw [stateB_iff_order, exchange_self t i (liftable_not_paired t i hi),
      exchange_next t i (liftable_not_paired t i hi)]
    exact liftable_order t i hi
  · intro hi
    have hp : t.partner i ≠ next i := by
      intro he
      have heq : exchange t i = t := by
        have hq : t.partner (next i) = i := by rw [← he, t.involutive]
        have hh : (exchange t i).partner = t.partner := by
          funext v
          change Equiv.swap i (next i) (t.partner (Equiv.swap i (next i) v)) = t.partner v
          by_cases hv : v = i
          · subst v; simp [he,hq]
          by_cases hvq : v = next i
          · subst v; simp [he,hq]
          have hvi : t.partner v ≠ i := by intro h; have := congrArg t.partner h; simp only [t.involutive v,he] at this; exact hvq this
          have hvn : t.partner v ≠ next i := by intro h; have := congrArg t.partner h; simp only [t.involutive v,hq] at this; exact hv this
          simp [Equiv.swap_apply_def,hv,hvq,hvi,hvn]
        exact matching_eq hh
      rw [heq,stateB_iff_order,he] at hi
      unfold before at hi
      omega
    rw [stateB_iff_order, exchange_self t i hp, exchange_next t i hp] at hi
    exact (liftable_iff_order t i).mpr hi

end OG.L1
