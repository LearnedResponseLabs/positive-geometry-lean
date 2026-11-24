/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Characteristic
noncomputable section
open scoped BigOperators
open Polynomial
namespace CyclicPoint.Layer7
variable {q : ℕ}

lemma evenCharpoly_substitution (d : Fin q → ℝ) :
    evenCharpoly d = C ((-1 : ℝ)^(q/2)) * X^(q % 2) *
      (rankTwoPoly d).comp (-X^2) := by
  classical
  unfold evenCharpoly rankTwoPoly
  simp only [sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : j % 2 = 0
  · simp only [he, if_true, mul_comp, C_comp, pow_comp, X_comp]
    have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
    have ha : q/2+j/2+(q-j)/2 = 2*(q/2) := by omega
    have hb : q%2+2*((q-j)/2) = q-j := by omega
    have hc : (-1 : ℝ[X]) ^ (q/2+j/2+(q-j)/2) = 1 := by
      rw [ha, pow_mul]
      norm_num
    rw [neg_pow ((X : ℝ[X])^2) ((q-j)/2)]
    simp only [map_mul, map_pow, map_neg, map_one]
    calc
      C (esymm d j) * X^(q-j) =
          ((-1 : ℝ[X])^(q/2+j/2+(q-j)/2)) * C (esymm d j) * X^(q%2+2*((q-j)/2)) := by rw [hc, hb, one_mul]
      _ = _ := by simp only [pow_add, pow_mul]; ring
  · simp [he]

theorem charpoly_rankTwo (s : Fin q → ℝ) : (weightedSign s).charpoly =
    C ((-1 : ℝ)^(q/2)) * X^(q % 2) * (rankTwoPoly (squaredWeights s)).comp (-X^2) := by
  rw [charpoly_weightedSign, evenCharpoly_substitution]
end CyclicPoint.Layer7
