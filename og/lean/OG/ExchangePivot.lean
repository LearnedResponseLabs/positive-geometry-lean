/- SPDX-License-Identifier: Apache-2.0 -/
import OG.AlmostTransversal
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem exchange_self {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (h : t.partner i ≠ next i) : (exchange t i).partner i = t.partner (next i) := by
  have hn : t.partner (next i) ≠ i := by
    intro he
    apply h
    simpa only [t.involutive (next i)] using (congrArg t.partner he).symm
  have hn' := t.noFixed (next i)
  have hq := next_ne i
  change (Equiv.swap i (next i)) (t.partner ((Equiv.swap i (next i)) i)) = _
  simp [Equiv.swap_apply_def,hn,hn',hq]

theorem exchange_next {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (h : t.partner i ≠ next i) : (exchange t i).partner (next i) = t.partner i := by
  have hn := t.noFixed i
  have hq := next_ne i
  change (Equiv.swap i (next i)) (t.partner ((Equiv.swap i (next i)) (next i))) = _
  simp [Equiv.swap_apply_def,h,hn,hq]

theorem exchange_other {N : ℕ} (t : Matching N) (i x : Fin (2*N))
    (hx : x ≠ i) (hxq : x ≠ next i) (hta : t.partner x ≠ i) (htb : t.partner x ≠ next i) :
    (exchange t i).partner x = t.partner x := by
  change (Equiv.swap i (next i)) (t.partner ((Equiv.swap i (next i)) x)) = _
  simp [Equiv.swap_apply_def,hx,hxq,hta,htb]

theorem exchange_necklace {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hi : liftable t i) : necklace (exchange t i) i = necklace t i := by
  have hp := liftable_not_paired t i hi
  have hq := adjacent_mem_necklace t i hp
  have hne := next_ne i
  have htpi := exchange_self t i hp
  have htpq := exchange_next t i hp
  have hp' : (exchange t i).partner i ≠ next i := by rw [htpi]; exact t.noFixed (next i)
  have hq' := adjacent_mem_necklace (exchange t i) i hp'
  have ha' : (exchange t i).partner (t.partner i) = next i := by
    rw [← htpq]; exact (exchange t i).involutive (next i)
  have hb' : (exchange t i).partner (t.partner (next i)) = i := by
    rw [← htpi]; exact (exchange t i).involutive i
  ext x
  by_cases hxi : x = i
  · subst x; simp only [self_mem_necklace,true_iff]
  by_cases hxq : x = next i
  · subst x; exact iff_of_true hq' hq
  by_cases hxa : x = t.partner i
  · subst x
    have hn := partner_not_mem_of_mem (exchange t i) i (next i) hq'
    rw [htpq] at hn
    exact iff_of_false hn (partner_not_mem_necklace t i)
  by_cases hxb : x = t.partner (next i)
  · subst x
    have hn := partner_not_mem_necklace (exchange t i) i
    rw [htpi] at hn
    exact iff_of_false hn (partner_not_mem_of_mem t i (next i) hq)
  have htx : t.partner x ≠ i := by
    intro he; exact hxa (by simpa only [t.involutive x] using congrArg t.partner he)
  have htxq : t.partner x ≠ next i := by
    intro he; exact hxb (by simpa only [t.involutive x] using congrArg t.partner he)
  simp only [necklace,Finset.mem_filter,Finset.mem_univ,true_and,
    exchange_other t i x hxi hxq htx htxq]

theorem pivotQ_necklace_exchange {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    fPivotQ t i = necklace (exchange t i) (next i) := by
  rw [necklace_transition,exchange_necklace t i hi,exchange_self t i (liftable_not_paired t i hi),pivotQ_eq]

/-- Alternating endpoints cannot be separated into opposite pairs by an interval. -/
theorem interval_meets_other {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i)
    (j : Fin (2*N)) (k : ℕ) (hip : i ∈ cycInterval N j.val k)
    (hib : t.partner (next i) ∈ cycInterval N j.val k) :
    next i ∈ cycInterval N j.val k ∨ t.partner i ∈ cycInterval N j.val k := by
  have ho := liftable_order t i hi
  unfold before at ho
  have hp := i.isLt
  have hq := (next i).isLt
  have ha := (t.partner i).isLt
  have hb := (t.partner (next i)).isLt
  have hj := j.isLt
  simp only [cycInterval,Finset.mem_filter,Finset.mem_univ,true_and] at hip hib ⊢
  rw [step_formula j.isLt i.isLt] at hip
  rw [step_formula j.isLt (t.partner (next i)).isLt] at hib
  rw [step_formula j.isLt (next i).isLt,step_formula j.isLt (t.partner i).isLt]
  rw [step_formula i.isLt (next i).isLt,step_formula i.isLt (t.partner (next i)).isLt,
    step_formula i.isLt (t.partner i).isLt] at ho
  have hv := next_val i
  split_ifs at * <;> omega

theorem pivotP_basis_exchange {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    IsBasis (exchange t i) (fPivotP t i) := by
  have hp := liftable_not_paired t i hi
  have hn := necklace_liftable t i hi
  have hne := next_ne i
  have hab : t.partner i ≠ t.partner (next i) := fun he => hne (t.involutive.injective he).symm
  have hbi : t.partner (next i) ≠ i := by
    intro he
    apply hp
    simpa only [t.involutive (next i)] using (congrArg t.partner he).symm
  have hmem (x) : x ∈ fPivotP t i ↔
      x = t.partner (next i) ∨ x ≠ next i ∧ x ∈ necklace t i := by
    rw [pivotP_eq]
    simp only [Finset.mem_insert,Finset.mem_erase]
  have hqP : next i ∉ fPivotP t i := by
    rw [hmem]
    have hh := t.noFixed (next i)
    tauto
  have haP : t.partner i ∉ fPivotP t i := by
    rw [hmem]
    exact fun h => h.elim hab (fun h => hn.2.2.1 h.2)
  apply almost_transversal_isBasis (exchange t i) (fPivotP t i) i (t.partner (next i))
    (next i) (t.partner i) (forced_pivot_basis t i hi).1
    (exchange_self t i hp) (exchange_next t i hp)
    ((hmem i).mpr (Or.inr ⟨hne.symm,hn.1⟩)) ((hmem _).mpr (Or.inl rfl)) hqP haP
  · intro x hx hxi hxb
    have hxI : x ∈ necklace t i := ((hmem x).mp hx).resolve_left hxb |>.2
    have hxq : x ≠ next i := fun he => hqP (he ▸ hx)
    have hxa : x ≠ t.partner i := fun he => haP (he ▸ hx)
    have htxi : t.partner x ≠ i := by
      intro he; exact hxa (by simpa only [t.involutive x] using congrArg t.partner he)
    have htxq : t.partner x ≠ next i := by
      intro he; exact hxb (by simpa only [t.involutive x] using congrArg t.partner he)
    rw [exchange_other t i x hxi hxq htxi htxq,hmem]
    have htxb : t.partner x ≠ t.partner (next i) := fun he => hxq (t.involutive.injective he)
    have htI := (necklace_transversal t i x).mp hxI
    tauto
  · intro j k he hf
    exact interval_meets_other t i hi j k.val he hf

end OG.L1

namespace OG
open L1

theorem forced_pivot {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    IsBasis t (fPivotP t i) ∧ ¬ IsBasis t (fPivotQ t i) ∧
    fPivotQ t i = necklace (exchange t i) (next i) ∧
    IsBasis (exchange t i) (fPivotP t i) :=
  ⟨forced_pivot_basis t i hi, forced_pivot_nonbasis t i hi,
    pivotQ_necklace_exchange t i hi, pivotP_basis_exchange t i hi⟩
end OG
#print axioms OG.forced_pivot
