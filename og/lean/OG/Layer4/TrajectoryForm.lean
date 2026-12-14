/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.Staircase
import OG.Layer4.Trajectory
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

/-- Membership after the first t exchanges of block h, for a facet starting below N. -/
def stageMem (j h t x : ℕ) : Prop :=
  if h < j then
    (h ≤ x ∧ x ≤ 2*h+1 ∧ x ≠ 2*h-t) ∨
    (2*h+3 ≤ x ∧ x < 2*j ∧ x % 2 = 1) ∨ x = 2*j ∨ (2*j+2 ≤ x ∧ x % 2 = 0)
  else if h = j then
    (j ≤ x ∧ x ≤ 2*j) ∨ (2*j+2 ≤ x ∧ x % 2 = 0)
  else
    (j ≤ x ∧ x < h+j) ∨ (if t ≤ h-j then x = 2*h-t else x = h+j) ∨
    (2*h+2 ≤ x ∧ x % 2 = 0)

lemma stageMem_end (j h x : ℕ) (hh : 1 ≤ h) :
    stageMem j h h x ↔ stageMem j (h+1) 0 x := by
  unfold stageMem
  split_ifs <;> omega

set_option maxHeartbeats 1500000 in
lemma stageMem_step (j h t x : ℕ) (hh : 1 ≤ h) (ht : t < h) :
    stageMem j h t x ↔ stageMem j h (t+1) (natSwap (2*h-1-t) (2*h-t) x) := by
  unfold stageMem natSwap
  split_ifs <;> omega

lemma mem_facet_linear {N : ℕ} (j : Fin N) (x : Fin (2*N)) :
    x ∈ cycInterval N j.val N ↔ j.val ≤ x.val ∧ x.val < j.val+N := by
  simp only [cycInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L1.step_formula (by have := j.isLt; omega) x.isLt]
  split_ifs <;> omega

lemma stageMem_top {N : ℕ} (j : Fin N) (x : Fin (2*N)) :
    stageMem j.val N 0 x.val ↔ x ∈ cycInterval N j.val N := by
  rw [mem_facet_linear]
  have hj := j.isLt
  have hx := x.isLt
  unfold stageMem
  split_ifs <;> omega

lemma trajAt_back {N : ℕ} (gs : List (Fin (2*N))) (J : Finset (Fin (2*N)))
    (m : ℕ) (hm : m < gs.length) :
    trajAt gs J m = swapSet gs[m] (trajAt gs J (m+1)) := by
  unfold trajAt
  rw [List.drop_eq_getElem_cons hm]
  rfl

lemma trajectory_block_back (N : ℕ) (j : Fin N) (h : ℕ) (hh : 1 ≤ h) (hhN : h < N)
    (ends : ∀ x : Fin (2*N),
      x ∈ trajAt (staircase N) (cycInterval N j.val N) (h.choose 2+h) ↔ stageMem j.val h h x.val)
    (t : ℕ) (ht : t ≤ h) : ∀ x : Fin (2*N),
    x ∈ trajAt (staircase N) (cycInterval N j.val N) (h.choose 2+t) ↔ stageMem j.val h t x.val := by
  induction ht using Nat.decreasingInduction with
  | self => exact ends
  | of_succ t th ih =>
    intro x
    obtain ⟨hm,hg⟩ := staircase_lookup N h t hhN th
    have hq : (succ (staircase N)[h.choose 2+t]).val = 2*h-t := by
      simp only [succ, hg]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [trajAt_back _ _ _ hm, mem_swapSet, show h.choose 2+t+1 = h.choose 2+(t+1) by omega,
      ih, swap_val, hg, hq]
    exact (stageMem_step _ _ _ _ hh th).symm

/-- Backwards induction through the blocks gives the displayed trajectory formula. -/
lemma staircase_trajectory_start (N : ℕ) (j : Fin N) (h : ℕ) (hh : 1 ≤ h) (hhN : h ≤ N) :
    ∀ x : Fin (2*N),
      x ∈ trajAt (staircase N) (cycInterval N j.val N) (h.choose 2) ↔ stageMem j.val h 0 x.val := by
  induction hhN using Nat.decreasingInduction with
  | self =>
    intro x
    rw [← staircase_length]
    simp only [trajAt, List.drop_length, List.foldr_nil]
    exact (stageMem_top j x).symm
  | of_succ h hN ih =>
    have ends : ∀ x : Fin (2*N),
        x ∈ trajAt (staircase N) (cycInterval N j.val N) (h.choose 2+h) ↔ stageMem j.val h h x.val := by
      intro x
      have he : h.choose 2+h = (h+1).choose 2 := by simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      rw [he, ih (by omega), stageMem_end _ _ _ hh]
    simpa using trajectory_block_back N j h hh hN ends 0 (by omega)

lemma staircase_trajectory_form (N : ℕ) (j : Fin N) (h : ℕ) (hh : 1 ≤ h) (hhN : h < N)
    (t : ℕ) (ht : t ≤ h) (x : Fin (2*N)) :
    x ∈ trajAt (staircase N) (cycInterval N j.val N) (h.choose 2+t) ↔ stageMem j.val h t x.val := by
  apply trajectory_block_back N j h hh hhN _ t ht x
  intro y
  have he : h.choose 2+h = (h+1).choose 2 := by simp [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  rw [he, staircase_trajectory_start N j (h+1) (by omega) (by omega), stageMem_end _ _ _ hh]

end OG.L4
