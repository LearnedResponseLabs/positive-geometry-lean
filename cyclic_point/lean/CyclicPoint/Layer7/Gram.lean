/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Substitution
noncomputable section
open scoped BigOperators
open Polynomial CyclicPoint.Layer3
namespace CyclicPoint.Layer7
variable {q : ℕ}

lemma eval_gram_negative_square (s : Fin q → ℝ) (x : ℝ) :
    (gram (weightedSign s)).charpoly.eval (-x^2) =
      (-1 : ℝ)^q * ((weightedSign s).charpoly.eval x)^2 := by
  classical
  let M := weightedSign s
  have ht : (Matrix.scalar (Fin q) x + M) = (Matrix.scalar (Fin q) x - M).transpose := by
    simp [M, Matrix.transpose_sub, Layer2.weightedSkew]
  have hp : Matrix.scalar (Fin q) (-x^2) - gram M =
      -((Matrix.scalar (Fin q) x - M) * (Matrix.scalar (Fin q) x + M)) := by
    simp [gram, M, Layer2.weightedSkew, Matrix.sub_mul, Matrix.mul_add,
      Matrix.scalar, pow_two]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal]
    split_ifs <;> ring
  rw [Matrix.eval_charpoly, hp, Matrix.det_neg, Matrix.det_mul, ht,
    Matrix.det_transpose, Fintype.card_fin, ← pow_two, Matrix.eval_charpoly]

theorem charpoly_gram (s : Fin q → ℝ) :
    (gram (weightedSign s)).charpoly = X^(q % 2) * (rankTwoPoly (squaredWeights s))^2 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0 : ℝ)).mono
  intro t ht
  have ht0 : t < 0 := ht
  let x := Real.sqrt (-t)
  have hx : x^2 = -t := Real.sq_sqrt (by linarith)
  have h := eval_gram_negative_square s x
  rw [charpoly_rankTwo] at h
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_neg] at h
  have hsign : ((-1 : ℝ)^(q/2))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [mul_pow, mul_pow, hsign, one_mul, ← pow_mul, Nat.mul_comm (q%2) 2, pow_mul, hx, neg_neg] at h
  simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_X]
  rw [h]
  have hp : (-1 : ℝ)^q * (-t)^(q%2) = t^(q%2) := by
    have hq : q = 2*(q/2)+q%2 := by omega
    conv_lhs => arg 1; rw [hq, pow_add, pow_mul]
    norm_num
    rcases Nat.mod_two_eq_zero_or_one q with he | he <;> simp [he]
  rw [← mul_assoc, hp]

end CyclicPoint.Layer7
