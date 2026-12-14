/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG

private theorem mem_facet_interval {N : ℕ} (j : Fin N) (x : Fin (2*N)) :
    x ∈ cycInterval N j.val N ↔ j.val ≤ x.val ∧ x.val < j.val + N := by
  simp only [cycInterval, Finset.mem_filter, Finset.mem_univ, true_and, Raw.step]
  by_cases h : j.val ≤ x.val
  · have he : x.val + 2*N - j.val = (x.val-j.val) + 2*N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pairCount_formula (N : ℕ) (j : Fin N) :
    pairCount N j = (j.val+N)/2 - (j.val+1)/2 := by
  let lo := (j.val+1)/2
  let hi := (j.val+N)/2
  have mem (k : Fin N) :
      ((⟨2*k.val, by omega⟩ : Fin (2*N)) ∈ cycInterval N j.val N ∧
       (⟨2*k.val+1, by omega⟩ : Fin (2*N)) ∈ cycInterval N j.val N) ↔
      lo ≤ k.val ∧ k.val < hi := by
    rw [mem_facet_interval, mem_facet_interval]
    dsimp [lo,hi]
    omega
  unfold pairCount
  simp_rw [mem]
  calc
    (Finset.univ.filter (fun k : Fin N => lo ≤ k.val ∧ k.val < hi)).card =
        (Finset.Ico lo hi).card := by
      apply Finset.card_bij (fun k _ => k.val)
      · intro k hk
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] using hk
      · intro a ha b hb hab
        exact Fin.ext hab
      · intro b hb
        have hb' : lo ≤ b ∧ b < hi := Finset.mem_Ico.mp hb
        have hN : b < N := by dsimp [hi] at hb'; omega
        refine ⟨⟨b,hN⟩, ?_, rfl⟩
        simpa using hb'
    _ = hi-lo := Nat.card_Ico lo hi

private theorem pairCount_parity (N : ℕ) (j : Fin N) :
    2 * pairCount N j + j.val % 2 + (j.val+N) % 2 = N := by
  rw [pairCount_formula]
  have := Nat.mod_add_div j.val 2
  have := Nat.mod_add_div (j.val+1) 2
  have := Nat.mod_add_div (j.val+N) 2
  omega

private theorem parity_sum (N : ℕ) : ∑ j ∈ Finset.range (2*N), j%2 = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem pair_count_sum (N : ℕ) : ∑ j : Fin N, pairCount N j = N.choose 2 := by
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) (rfl)
    (fun j _ => pairCount_parity N j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  have hp : (∑ j : Fin N, j.val%2) + (∑ j : Fin N, (j.val+N)%2) = N := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j%2),
      Fin.sum_univ_eq_sum_range (fun j => (j+N)%2)]
    simpa only [two_mul, Finset.sum_range_add, Nat.add_comm] using parity_sum N
  have ht : 2 * (∑ j : Fin N, pairCount N j) + N = N*N := by omega
  rw [Nat.choose_two_right]
  have hmul : N*(N-1) = N*N-N := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hmul]
  omega

end OG
#print axioms OG.pair_count_sum
