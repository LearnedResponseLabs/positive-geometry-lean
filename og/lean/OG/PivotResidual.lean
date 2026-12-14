/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ExchangePivot
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem necklace_swap_nonbasis {N : ℕ} (t : Matching N) (j a b : Fin (2*N))
    (hb : b ∉ necklace t j) (hba : before j b a) :
    ¬ IsBasis t (insert b ((necklace t j).erase a)) := by
  let len := Raw.step (2*N) j.val b.val + 1
  have hlen : len < 2*N+1 := by
    have := Nat.mod_lt (b.val+2*N-j.val) (Nat.zero_lt_of_lt j.isLt)
    dsimp [len,Raw.step] at *
    omega
  let W := cycInterval N j.val len
  have hbW : b ∈ W := by simp [W,cycInterval,len]
  have haW : a ∉ W := by
    simp only [W,cycInterval,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold before at hba
    dsimp [len]; omega
  have he : insert b ((necklace t j).erase a) ∩ W = insert b (necklace t j ∩ W) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase]
    grind
  intro h
  have hh := h.2 j ⟨len,hlen⟩
  change (insert b ((necklace t j).erase a) ∩ W).card ≤ cyclicRank t W at hh
  rw [he,Finset.card_insert_of_notMem (by simp [hb]),necklace_interval_rank] at hh
  dsimp only [W] at hh
  omega

theorem before_next_away {N : ℕ} (i x y : Fin (2*N)) (hx : x ≠ i) (hy : y ≠ i)
    (h : before i x y) : before (next i) x y := by
  have hxx : x.val ≠ i.val := fun h => hx (Fin.ext h)
  have hyy : y.val ≠ i.val := fun h => hy (Fin.ext h)
  have hi := i.isLt; have hxl := x.isLt; have hyl := y.isLt
  unfold before at *
  rw [step_formula i.isLt x.isLt,step_formula i.isLt y.isLt] at h
  rw [step_formula (next i).isLt x.isLt,step_formula (next i).isLt y.isLt,next_val]
  split_ifs at * <;> omega

theorem pivot_residual_nonbasis {N : ℕ} (t : Matching N) (i : Fin (2*N)) (ht : liftable t i)
    (K : Finset (Fin (2*N))) (x y : Fin (2*N))
    (hiK : i ∉ K) (hqK : next i ∉ K) (hxK : x ∉ K) (hyK : y ∉ K)
    (hxi : x ≠ i) (hxq : x ≠ next i) (hyi : y ≠ i) (hyq : y ≠ next i)
    (hxy : x ≠ y)
    (hP : fPivotP t i = insert i (insert x K))
    (hyP : y ∉ fPivotP t i)
    (horder : before i (t.partner (next i)) x ∨ before i y (t.partner i)) :
    ¬ IsBasis (exchange t i) (insert i (insert (next i) K)) ∨
      ¬ IsBasis (exchange t i) (insert x (insert y K)) := by
  classical
  have hn := necklace_liftable t i ht
  have hp := liftable_not_paired t i ht
  have hiq := (next_ne i).symm
  have hbq := t.noFixed (next i)
  have hapi := t.noFixed i
  have hab : t.partner i ≠ t.partner (next i) := fun h => hiq (t.involutive.injective h)
  have hbi : t.partner (next i) ≠ i := by
    intro h
    have hh := congrArg t.partner h
    rw [t.involutive] at hh
    exact hp hh.symm
  have hI : necklace t i = insert (next i) ((fPivotP t i).erase (t.partner (next i))) := by
    rw [pivotP_eq]
    ext z
    simp only [Finset.mem_insert,Finset.mem_erase]
    grind
  rcases horder with ho | ho
  · left
    have hxb : x ≠ t.partner (next i) := by
      intro h; rw [h] at ho; exact (Nat.lt_irrefl _ ho)
    have hbK : t.partner (next i) ∈ K := by
      have hh : t.partner (next i) ∈ fPivotP t i := by rw [pivotP_eq]; exact Finset.mem_insert_self _ _
      rw [hP] at hh
      simpa only [Finset.mem_insert,hbi,Ne.symm hxb,false_or] using hh
    have he : insert i (insert (next i) K) =
        insert (t.partner (next i)) ((necklace (exchange t i) i).erase x) := by
      rw [exchange_necklace t i ht,hI,hP]
      ext z
      simp only [Finset.mem_insert,Finset.mem_erase]
      grind
    rw [he]
    apply necklace_swap_nonbasis
    · rw [exchange_necklace t i ht]; exact hn.2.2.2.1
    · exact ho
  · right
    have hya : y ≠ t.partner i := by intro h; rw [h] at ho; exact Nat.lt_irrefl _ ho
    have hyI : y ∉ necklace t i := by
      intro hh
      apply hyP
      rw [pivotP_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyq,hh⟩)
    have heN : necklace (exchange t i) (next (next i)) =
        insert (t.partner i) (((fPivotP t i).erase i)) := by
      rw [necklace_transition,necklace_transition,exchange_necklace t i ht,
        exchange_self t i hp,exchange_next t i hp,pivotP_eq]
      ext z
      simp only [Finset.mem_insert,Finset.mem_erase]
      grind
    have he : insert x (insert y K) =
        insert y ((necklace (exchange t i) (next (next i))).erase (t.partner i)) := by
      rw [heN,hP]
      have haP : t.partner i ∉ fPivotP t i := by
        rw [pivotP_eq]
        simp only [Finset.mem_insert,Finset.mem_erase,not_or]
        exact ⟨hab,fun h => hn.2.2.1 h.2⟩
      rw [hP] at haP
      ext z
      simp only [Finset.mem_insert,Finset.mem_erase] at *
      grind
    rw [he]
    apply necklace_swap_nonbasis
    · rw [heN]
      simp only [Finset.mem_insert,Finset.mem_erase,not_or]
      exact ⟨hya,fun h => hyP h.2⟩
    · exact before_next_away (next i) y (t.partner i) hyq hp
        (before_next_away i y (t.partner i) hyi hapi ho)

end OG.L1
