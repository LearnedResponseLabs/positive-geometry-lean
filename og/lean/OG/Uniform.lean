/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Algebra.BigOperators.Fin
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG

private def lower (N : ℕ) (i : Fin N) : Fin (2*N) := ⟨i.val, by omega⟩
private def upper (N : ℕ) (i : Fin N) : Fin (2*N) := ⟨N+i.val, by omega⟩

private theorem step_formula {m a b : ℕ} (ha : a < m) (hb : b < m) :
    Raw.step m a b = if a ≤ b then b-a else b+m-a := by
  unfold Raw.step
  split_ifs with h
  · rw [show b+m-a = b-a+m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem opposite_steps (N : ℕ) (j : Fin (2*N)) (i : Fin N) :
    (Raw.step (2*N) j.val (lower N i).val < N ∨ Raw.step (2*N) j.val (upper N i).val < N) ∧
    N ≤ max (Raw.step (2*N) j.val (lower N i).val) (Raw.step (2*N) j.val (upper N i).val) := by
  rw [step_formula j.isLt (lower N i).isLt, step_formula j.isLt (upper N i).isLt]
  dsimp [lower,upper]
  split_ifs <;> omega

private theorem sum_halves (N : ℕ) (f : Fin (2*N) → ℕ) :
    ∑ x, f x = (∑ i : Fin N, f (lower N i)) + ∑ i : Fin N, f (upper N i) := by
  calc
    _ = ∑ i : Fin (N+N), f (i.cast (by omega)) := (Fin.sum_congr' f (by omega)).symm
    _ = _ := by rw [Fin.sum_univ_add]; rfl

private theorem rank_top (N : ℕ) (W : Finset (Fin (2*N))) :
    cyclicRank (top N) W = ∑ i : Fin N, if lower N i ∈ W ∨ upper N i ∈ W then 1 else 0 := by
  unfold cyclicRank
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, sum_halves]
  have hl (i : Fin N) :
      (if lower N i < (top N).partner (lower N i) ∧
          (lower N i ∈ W ∨ (top N).partner (lower N i) ∈ W) then (1 : ℕ) else 0) =
      if lower N i ∈ W ∨ upper N i ∈ W then 1 else 0 := by
    have hi := i.isLt
    simp [top, lower, upper, Fin.lt_def, hi, Nat.add_comm, show 0 < N by omega]
  have hu (i : Fin N) :
      (if upper N i < (top N).partner (upper N i) ∧
          (upper N i ∈ W ∨ (top N).partner (upper N i) ∈ W) then (1 : ℕ) else 0) = 0 := by
    have hi := i.isLt
    simp [top, upper, Fin.lt_def, show ¬ N+i.val < N by omega, show ¬N+i.val < i.val by omega]
  simp_rw [hl,hu]
  simp

private theorem card_halves (N : ℕ) (W : Finset (Fin (2*N))) :
    W.card = (∑ i : Fin N, if lower N i ∈ W then 1 else 0) +
      ∑ i : Fin N, if upper N i ∈ W then 1 else 0 := by
  calc
    W.card = ∑ x : Fin (2*N), if x ∈ W then 1 else 0 := by simp
    _ = _ := sum_halves N _

theorem top_uniform (N : ℕ) (I : TP.Subset (2*N) N) : IsBasis (top N) I.val := by
  refine ⟨I.property, ?_⟩
  intro j k
  let W := cycInterval N j.val k.val
  have memW (x : Fin (2*N)) : x ∈ W ↔ Raw.step (2*N) j.val x.val < k.val := by
    simp [W,cycInterval]
  by_cases hk : k.val ≤ N
  · have hn (i : Fin N) : ¬(lower N i ∈ W ∧ upper N i ∈ W) := by
      rw [memW,memW]
      have := (opposite_steps N j i).2
      omega
    have hr : cyclicRank (top N) W = W.card := by
      rw [rank_top,card_halves,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hni := hn i
      by_cases hl : lower N i ∈ W <;> by_cases hu : upper N i ∈ W <;> simp only [hl, hu, or_self, true_or, or_true, if_true, if_false, Nat.add_zero, Nat.zero_add]
      exact False.elim (hni ⟨hl, hu⟩)
    change (I.val ∩ W).card ≤ cyclicRank (top N) W
    rw [hr]
    exact Finset.card_le_card Finset.inter_subset_right
  · have hm (i : Fin N) : lower N i ∈ W ∨ upper N i ∈ W := by
      rw [memW,memW]
      have := (opposite_steps N j i).1
      omega
    have hr : cyclicRank (top N) W = N := by
      rw [rank_top]
      simp only [hm, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    change (I.val ∩ W).card ≤ cyclicRank (top N) W
    rw [hr]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq I.property

end OG
#print axioms OG.top_uniform
