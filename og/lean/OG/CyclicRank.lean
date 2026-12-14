/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Transversal
import OG.LiftableOrder
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem necklace_interval_rank {N : ℕ} (t : Matching N) (j : Fin (2*N)) (k : ℕ) :
    ((necklace t j) ∩ cycInterval N j.val k).card = cyclicRank t (cycInterval N j.val k) := by
  classical
  let W := cycInterval N j.val k
  change ((necklace t j) ∩ W).card = _
  unfold cyclicRank
  apply Finset.card_bij (fun x _ => min x (t.partner x))
  · intro x hx
    have hxW := (Finset.mem_inter.mp hx).2
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hxlt : x < t.partner x
    · rw [min_eq_left hxlt.le]; exact ⟨hxlt,Or.inl hxW⟩
    · have ht : t.partner x < x := lt_of_le_of_ne (le_of_not_gt hxlt) (t.noFixed x)
      rw [min_eq_right ht.le,t.involutive x]; exact ⟨ht,Or.inr hxW⟩
  · intro x hx y hy he
    have hxI := (Finset.mem_inter.mp hx).1
    have hyI := (Finset.mem_inter.mp hy).1
    have hnx := (necklace_transversal t j x).mp hxI
    have hny := (necklace_transversal t j y).mp hyI
    rcases min_cases x (t.partner x) with hx' | hx'
    all_goals rcases min_cases y (t.partner y) with hy' | hy'
    all_goals rw [hx'.1,hy'.1] at he
    · exact he
    · exact False.elim (hny (he ▸ hxI))
    · exact False.elim (hnx (he.symm ▸ hyI))
    · exact t.involutive.injective he
  · intro b hb
    obtain ⟨hblt,hbW⟩ := (Finset.mem_filter.mp hb).2
    by_cases hbn : b ∈ necklace t j
    · refine ⟨b,Finset.mem_inter.mpr ⟨hbn,?_⟩,min_eq_left hblt.le⟩
      simp only [necklace,Finset.mem_filter,Finset.mem_univ,true_and] at hbn
      simp only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and] at hbW ⊢
      omega
    · have hpn : t.partner b ∈ necklace t j := by
        by_contra hn
        exact hbn ((necklace_transversal t j b).mpr hn)
      refine ⟨t.partner b,Finset.mem_inter.mpr ⟨hpn,?_⟩,?_⟩
      · simp only [necklace,Finset.mem_filter,Finset.mem_univ,true_and,t.involutive b] at hpn
        simp only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and] at hbW ⊢
        omega
      · rw [t.involutive b,min_eq_right hblt.le]

theorem pivotQ_eq {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    fPivotQ t i = insert (t.partner (next i)) ((necklace t i).erase i) := by
  ext x
  simp only [fPivotQ, Raw.fPivotQ, Raw.pivot, Finset.mem_filter, Finset.mem_univ,
    true_and, encode_length, Finset.mem_insert, Finset.mem_erase, necklace]
  have hg : t.encode.getD ((i.val+1) % (2*N)) 0 = (t.partner (next i)).val := encode_get t (next i)
  rw [hg]
  simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    bne_iff_ne, List.contains_iff_mem, beq_iff_eq, Raw.necklace, List.mem_filter,
    List.mem_range, encode_length, decide_eq_true_eq, encode_get]
  have hx := x.isLt
  simp only [ne_eq, ← Fin.val_inj]
  tauto

theorem pivotQ_from_next {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    fPivotQ t i = insert (t.partner (next i)) ((necklace t (next i)).erase (t.partner i)) := by
  rw [pivotQ_eq,necklace_transition]
  have ha := partner_not_mem_necklace t i
  ext x
  simp only [Finset.mem_insert,Finset.mem_erase]
  grind

theorem liftable_order_next {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    before (next i) (t.partner (next i)) (t.partner i) := by
  have hh := (liftable_order t i hi).2
  unfold before at hh ⊢
  have ha := (t.partner i).isLt
  have hb := (t.partner (next i)).isLt
  have hi' := i.isLt
  have hn1 : (t.partner i).val ≠ i.val := fun he => t.noFixed i (Fin.ext he)
  have hn2 : (t.partner (next i)).val ≠ i.val := by
    intro he
    apply liftable_not_paired t i hi
    have he' := congrArg t.partner (Fin.ext he : t.partner (next i) = i)
    simpa only [t.involutive (next i)] using he'.symm
  rw [step_formula i.isLt (t.partner (next i)).isLt,step_formula i.isLt (t.partner i).isLt] at hh
  rw [step_formula (next i).isLt (t.partner (next i)).isLt,
    step_formula (next i).isLt (t.partner i).isLt,next_val]
  split_ifs at * <;> omega

theorem forced_pivot_nonbasis {N : ℕ} (t : Matching N) (i : Fin (2*N)) (hi : liftable t i) :
    ¬ IsBasis t (fPivotQ t i) := by
  let q := next i
  let a := t.partner i
  let b := t.partner q
  let len := Raw.step (2*N) q.val b.val + 1
  have hlen : len < 2*N+1 := by
    have := Nat.mod_lt (b.val+2*N-q.val) (Nat.zero_lt_of_lt i.isLt)
    dsimp [len,Raw.step] at *
    omega
  let W := cycInterval N q.val len
  have hbW : b ∈ W := by simp [W,cycInterval,len]
  have haW : a ∉ W := by
    have h := liftable_order_next t i hi
    simp only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and]
    change ¬ Raw.step (2*N) q.val a.val < len
    change Raw.step (2*N) q.val b.val < Raw.step (2*N) q.val a.val at h
    dsimp [len]; omega
  have hbI : b ∉ necklace t q := partner_not_mem_necklace t q
  have he : fPivotQ t i ∩ W = insert b (necklace t q ∩ W) := by
    rw [pivotQ_from_next]
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
    change ((x = b ∨ x ≠ a ∧ x ∈ necklace t q) ∧ x ∈ W) ↔ _
    grind
  intro h
  have hb := h.2 q ⟨len,hlen⟩
  change (fPivotQ t i ∩ W).card ≤ cyclicRank t W at hb
  rw [he,Finset.card_insert_of_notMem (by simp [hbI]),necklace_interval_rank] at hb
  dsimp only [W] at hb
  omega

end OG.L1
