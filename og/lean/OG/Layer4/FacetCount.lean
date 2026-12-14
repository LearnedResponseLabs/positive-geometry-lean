/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.Vanishing
import OG.PairCount
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L4

lemma triangular_sum {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    ∑ m ∈ Finset.range (N.choose 2), f m =
      ∑ h ∈ Finset.range N, ∑ t ∈ Finset.range h, f (h.choose 2+t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N+1).choose 2 = N.choose 2+N by simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm],
      Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma alternating_sum (n : ℕ) :
    ∑ t ∈ Finset.range n, (if t % 2 = 0 then (1 : ℤ) else -1) = Int.ofNat (n % 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> simp only [Int.ofNat_eq_natCast] <;> omega

lemma parity_sum (n : ℕ) : ∑ t ∈ Finset.range n, Int.ofNat (t % 2) = Int.ofNat (n/2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [Int.ofNat_eq_natCast]; omega

lemma staircase_splits_iff (N : ℕ) (j : Fin N) (h t : ℕ) (hh : 1 ≤ h) (hhN : h < N) (ht : t < h)
    (hm : h.choose 2+t < (staircase N).length) :
    Splits (trajAt (staircase N) (cycInterval N j.val N) (h.choose 2+t+1)) (staircase N)[h.choose 2+t] ↔
      h < j.val ∨ (j.val < h ∧ t < h-j.val) := by
  have hg := (staircase_lookup N h t hhN ht).choose_spec
  have hq : (succ (staircase N)[h.choose 2+t]).val = 2*h-t := by
    simp only [succ,hg]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hne : (staircase N)[h.choose 2+t] ≠ succ (staircase N)[h.choose 2+t] := by
    intro he; have := congrArg Fin.val he; omega
  rw [splits_iff _ _ hne]
  simp_rw [show h.choose 2+t+1 = h.choose 2+(t+1) by omega,
    staircase_trajectory_form N j h hh hhN (t+1) (by omega), hg, hq]
  unfold stageMem
  split_ifs <;> omega

lemma staircase_splitWeight (N : ℕ) (j : Fin N) (h t : ℕ) (hh : 1 ≤ h) (hhN : h < N) (ht : t < h) :
    splitWeight (staircase N) (cycInterval N j.val N) (h.choose 2+t) =
      if h < j.val ∨ (j.val < h ∧ t < h-j.val) then (if t%2=0 then (1 : ℤ) else -1) else 0 := by
  obtain ⟨hm,hg⟩ := staircase_lookup N h t hhN ht
  unfold splitWeight
  rw [List.getElem?_eq_getElem hm]
  simp only
  simp only [staircase_splits_iff N j h t hh hhN ht hm, hg]
  split_ifs <;> omega

lemma alternating_prefix (h j : ℕ) :
    ∑ t ∈ Finset.range h,
      (if h < j ∨ (j < h ∧ t < h-j) then (if t%2=0 then (1 : ℤ) else -1) else 0) =
        if h < j then Int.ofNat (h%2) else Int.ofNat ((h-j)%2) := by
  by_cases hj : h < j
  · simp only [hj, true_or, ↓reduceIte]
    exact alternating_sum h
  · have he : ∀ t, (h < j ∨ (j < h ∧ t < h-j)) ↔ t < h-j := by intro t; omega
    simp_rw [he]
    have hle : h-j ≤ h := by omega
    calc
      _ = ∑ t ∈ Finset.range (h-j), (if t < h-j then (if t%2=0 then (1 : ℤ) else -1) else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono hle)
        intro t ht hnt
        have hn : ¬ t < h-j := by simpa using hnt
        simp [hn]
      _ = ∑ t ∈ Finset.range (h-j), (if t%2=0 then (1 : ℤ) else -1) := by
        apply Finset.sum_congr rfl
        intro t ht; rw [if_pos (Finset.mem_range.mp ht)]
      _ = _ := by rw [alternating_sum, if_neg hj]

lemma split_block_sum (N j : ℕ) (hj : j ≤ N) :
    ∑ h ∈ Finset.range N, (if h < j then Int.ofNat (h%2) else Int.ofNat ((h-j)%2)) =
      Int.ofNat (j/2) + Int.ofNat ((N-j)/2) := by
  conv_lhs => rw [show N = j+(N-j) by omega, Finset.sum_range_add]
  have he1 : (∑ h ∈ Finset.range j, if h < j then Int.ofNat (h%2) else Int.ofNat ((h-j)%2)) =
      ∑ h ∈ Finset.range j, Int.ofNat (h%2) := by
    apply Finset.sum_congr rfl
    intro h hh; rw [if_pos (Finset.mem_range.mp hh)]
  have he2 : (∑ h ∈ Finset.range (N-j),
      if j+h < j then Int.ofNat ((j+h)%2) else Int.ofNat ((j+h-j)%2)) =
      ∑ h ∈ Finset.range (N-j), Int.ofNat (h%2) := by
    simp only [Nat.add_sub_cancel_left, show ∀ h, ¬ j+h < j by omega, ↓reduceIte]
  rw [he1,he2,parity_sum,parity_sum]

lemma cValue_staircase_formula (N : ℕ) (j : Fin N) :
    cValue (staircase N) (cycInterval N j.val N) = Int.ofNat (j.val/2) + Int.ofNat ((N-j.val)/2) := by
  unfold cValue
  rw [staircase_length, triangular_sum]
  calc
    _ = ∑ h ∈ Finset.range N, if h < j.val then Int.ofNat (h%2) else Int.ofNat ((h-j.val)%2) := by
      apply Finset.sum_congr rfl
      intro h hh
      by_cases hz : h = 0
      · subst h; by_cases hj : 0 < j.val <;> simp [hj] <;> omega
      · have hh1 : 1 ≤ h := by omega
        have hN : h < N := Finset.mem_range.mp hh
        rw [← alternating_prefix h j.val]
        apply Finset.sum_congr rfl
        intro t ht
        exact staircase_splitWeight N j h t hh1 hN (Finset.mem_range.mp ht)
    _ = _ := split_block_sum N j.val (by omega)

lemma pairCount_closed (N : ℕ) (j : Fin N) : pairCount N j = j.val/2+(N-j.val)/2 := by
  let lo := (j.val+1)/2
  let hi := (j.val+N)/2
  have mem (k : Fin N) :
      ((⟨2*k.val, by omega⟩ : Fin (2*N)) ∈ cycInterval N j.val N ∧
       (⟨2*k.val+1, by omega⟩ : Fin (2*N)) ∈ cycInterval N j.val N) ↔
      lo ≤ k.val ∧ k.val < hi := by
    rw [mem_facet_linear,mem_facet_linear]
    dsimp [lo,hi]; omega
  unfold pairCount
  simp_rw [mem]
  have he : (Finset.univ.filter (fun k : Fin N => lo ≤ k.val ∧ k.val < hi)).card =
      (Finset.Ico lo hi).card := by
    apply Finset.card_bij (fun k _ => k.val)
    · intro k hk
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico] using hk
    · intro a ha b hb hab; exact Fin.ext hab
    · intro b hb
      have hb' := Finset.mem_Ico.mp hb
      have hbN : b < N := by dsimp [hi] at hb'; omega
      exact ⟨⟨b,hbN⟩, by simpa using hb', rfl⟩
  rw [he,Nat.card_Ico]
  dsimp [lo,hi]
  omega

lemma cj_staircase_candidate (N : ℕ) (hN : 3 ≤ N) (j : Fin N) :
    cValue (staircase N) (cycInterval N j.val N) = (pairCount N j : ℤ) ∧
      pairCount N j = j.val/2+(N-j.val)/2 := by
  rw [cValue_staircase_formula,pairCount_closed]
  simp

end OG.L4
