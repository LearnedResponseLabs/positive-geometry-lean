/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ResolutionMembership
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem stateB_crossWeight {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : stateB t i) :
    crossWeight (i.val,(t.partner i).val) ((next i).val,(t.partner (next i)).val) = 1 := by
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  have hh := hi
  simp only [stateB,Raw.stateB,encode_length,encode_get,hg,Bool.and_eq_true] at hh
  exact if_pos hh.2

theorem liftable_crossWeight {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    crossWeight (i.val,(t.partner i).val) ((next i).val,(t.partner (next i)).val) = 0 := by
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  have hC : Raw.stateC t.encode i.val = false := by
    have hh := hi
    simp only [liftable, Raw.liftable, Bool.and_eq_true] at hh
    simpa using hh.1
  have hX : Raw.crosses (i.val,(t.partner i).val)
      ((next i).val,(t.partner (next i)).val) = false := by
    have hh := hi
    simp only [liftable, Raw.liftable, Raw.stateB, hC] at hh
    simp only [encode_length,encode_get,hg] at hh
    simpa only [Bool.not_false,Bool.true_and,Bool.not_eq_true',next] using hh
  simp [crossWeight,hX]

theorem xing_raise {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    xing (exchange t i) = xing t + 1 := by
  have hp := liftable_not_paired t i hi
  have h := xing_exchange t i hp
  have hB := stateB_crossWeight (exchange t i) i ((liftable_exchange_iff t i).mp hi)
  rw [exchange_self t i hp,exchange_next t i hp] at hB
  rw [liftable_crossWeight t i hi,hB,add_zero] at h
  exact h

theorem covers_raise {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    Covers t (exchange t i) := by
  refine ⟨?_,(xing_raise t i hi).symm⟩
  have h := resolves_exchange_stateB (exchange t i) i ((liftable_exchange_iff t i).mp hi)
  rwa [exchange_involutive] at h

end OG.L1
namespace OG
open L1

theorem trichotomy {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    (liftable t i → before i (next i) (t.partner (next i)) ∧
      before i (t.partner (next i)) (t.partner i) ∧
      xing (exchange t i) = xing t + 1 ∧ Covers t (exchange t i)) ∧
    (stateB t i → before i (next i) (t.partner i) ∧
      before i (t.partner i) (t.partner (next i)) ∧
      xing (exchange t i) + 1 = xing t ∧ Covers (exchange t i) t) ∧
    (liftable t i ↔ stateB (exchange t i) i) := by
  refine ⟨?_,?_,liftable_exchange_iff t i⟩
  · intro hi
    exact ⟨(liftable_order t i hi).1,(liftable_order t i hi).2,
      xing_raise t i hi,covers_raise t i hi⟩
  · intro hi
    have he : liftable (exchange t i) i :=
      (liftable_exchange_iff (exchange t i) i).mpr (by rwa [exchange_involutive])
    have hx := xing_raise (exchange t i) i he
    have hc := covers_raise (exchange t i) i he
    rw [exchange_involutive] at hx hc
    exact ⟨((stateB_iff_order t i).mp hi).1,((stateB_iff_order t i).mp hi).2,hx.symm,hc⟩

end OG
#print axioms OG.trichotomy
