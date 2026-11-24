/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Triangular
import CyclicPoint.AllRank.Spectral
noncomputable section
open scoped BigOperators
open Polynomial CyclicPoint.Layer3 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {q : ℕ}

lemma oddCharpoly_substitution (d : Fin q → ℝ) (hq : 1 ≤ q) :
    oddCharpoly d = C ((-1 : ℝ)^((q-1)/2)) * X^(2-q%2) * (oddRootPoly d).comp (-X^2) := by
  classical
  unfold oddCharpoly oddRootPoly
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mod, zero_ne_one, if_false, add_zero, sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j < q := Finset.mem_range.mp hj
  by_cases he : j % 2 = 0
  · have ho : (j+1)%2=1 := by omega
    simp only [he, ho, if_true, mul_comp, C_comp, pow_comp, X_comp]
    have ha : (q-1)/2+j/2+(q-1-j)/2 = 2*((q-1)/2) := by omega
    have hb : 2-q%2+2*((q-1-j)/2) = q+1-(j+1) := by omega
    have hc : (-1 : ℝ[X])^((q-1)/2+j/2+(q-1-j)/2) = 1 := by
      rw [ha, pow_mul]; norm_num
    rw [neg_pow ((X : ℝ[X])^2) ((q-1-j)/2)]
    simp only [map_mul, map_pow, map_neg, map_one]
    calc
      _ = ((-1 : ℝ[X])^((q-1)/2+j/2+(q-1-j)/2)) *
          C (esymm d (j+1) / esymm d 1) * X^(2-q%2+2*((q-1-j)/2)) := by rw [hc, hb, one_mul]
      _ = _ := by simp only [pow_add, pow_mul]; ring
  · have ho : (j+1)%2 ≠ 1 := by omega
    simp [he, ho]

theorem charpoly_gram_compressed (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) :
    (gram (compressed s)).charpoly = X^(2 - q % 2) * (oddRootPoly (squaredWeights s))^2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0 : ℝ)).mono
  intro t ht
  have ht0 : t < 0 := ht
  let x := Real.sqrt (-t)
  have hx : x^2 = -t := Real.sq_sqrt (by linarith)
  have h := eval_gram_negative_square (compressed s) (compressed_skew s) x
  rw [charpoly_compressed_pos s hs hq, oddCharpoly_substitution _ hq] at h
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_neg] at h
  have hsign : ((-1 : ℝ)^((q-1)/2))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [mul_pow, mul_pow, hsign, one_mul, ← pow_mul, Nat.mul_comm (2-q%2) 2, pow_mul, hx, neg_neg] at h
  simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_X]
  rw [h]
  have hp : (-1 : ℝ)^q * (-t)^(2-q%2) = t^(2-q%2) := by
    have hq' : q = 2*(q/2)+q%2 := by omega
    conv_lhs => arg 1; rw [hq', pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one q with he | he <;> simp [he]
  rw [← mul_assoc, hp]
end CyclicPoint.AllRank
