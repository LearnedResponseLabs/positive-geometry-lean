/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Border
import Mathlib.LinearAlgebra.Matrix.Block
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer7 Polynomial
namespace CyclicPoint.AllRank
variable {q : ℕ}

lemma rankOne_minor (s : Fin q → ℝ) (J : Finset (Fin q)) :
    ((weightedSign s - Matrix.vecMulVec s s).submatrix (Subtype.val : J → Fin q) Subtype.val).det =
      (-1 : ℝ)^J.card * ∏ a ∈ J, s a ^ 2 := by
  classical
  let B : Matrix J J ℝ := (weightedSign s - Matrix.vecMulVec s s).submatrix (Subtype.val : J → Fin q) Subtype.val
  have ht : B.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : (i : Fin q) < (j : Fin q) := hij
    simp [B, Matrix.submatrix_apply, weightedSign, Matrix.diagonal_mul,
      Matrix.mul_diagonal, signMatrix, hij', Matrix.vecMulVec]
  rw [Matrix.det_of_lowerTriangular _ ht]
  have he : ∀ a : J, B a a = -(s a ^ 2) := by
    intro a
    simp [B, Matrix.submatrix_apply, weightedSign, Matrix.diagonal_mul,
      Matrix.mul_diagonal, signMatrix, Matrix.vecMulVec, pow_two]
  change (∏ a : J, B a a) = _
  simp_rw [he]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_coe]
  congr 1
  exact Finset.prod_coe_sort J (fun a => s a ^ 2)

lemma rankOne_charpoly (s : Fin q → ℝ) :
    (weightedSign s - Matrix.vecMulVec s s).charpoly =
      ∑ j ∈ Finset.range (q+1), C (esymm (squaredWeights s) j) * X^(q-j) := by
  classical
  let A := weightedSign s - Matrix.vecMulVec s s
  have hc (j : ℕ) (hj : j ≤ q) : A.charpoly.coeff (q-j) = esymm (squaredWeights s) j := by
    have hh := Matrix.charpoly_coeff_eq_sum_minors A j (by simpa using hj)
    simp only [Fintype.card_fin] at hh
    rw [hh]
    have hsum : (∑ J ∈ Finset.univ.powersetCard j,
        (A.submatrix (Subtype.val : J → Fin q) Subtype.val).det) =
        (-1 : ℝ)^j * esymm (squaredWeights s) j := by
      unfold esymm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [rankOne_minor, (Finset.mem_powersetCard.mp hJ).2]
      rfl
    rw [hsum, ← mul_assoc, ← pow_two]
    have he : ((-1 : ℝ)^j)^2 = 1 := by rw [← pow_mul, Nat.mul_comm j 2, pow_mul]; norm_num
    rw [he, one_mul]
  rw [A.charpoly.as_sum_range_C_mul_X_pow, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
  simp only [Nat.add_sub_cancel, hc j hjq]

lemma cofactor_weighted_eval (s : Fin (q+1) → ℝ) (x : ℝ) :
    Layer1.cofactor (Matrix.scalar (Fin (q+1)) x - weightedSign s) s s =
      ∑ j ∈ Finset.range (q+1+1), if j % 2 = 1 then
        esymm (squaredWeights s) j * x^(q+1-j) else 0 := by
  have h := det_rankOne_update (Matrix.scalar (Fin (q+1)) x - weightedSign s) s s
  have hmat : Matrix.scalar (Fin (q+1)) x - weightedSign s + Matrix.vecMulVec s s =
      Matrix.scalar (Fin (q+1)) x - (weightedSign s - Matrix.vecMulVec s s) := by abel
  rw [hmat, ← Matrix.eval_charpoly, rankOne_charpoly, ← Matrix.eval_charpoly, charpoly_weightedSign] at h
  simp only [evenCharpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, apply_ite, eval_zero] at h
  have hs : (∑ j ∈ Finset.range (q+1+1), esymm (squaredWeights s) j * x^(q+1-j)) =
      (∑ j ∈ Finset.range (q+1+1), if j % 2 = 0 then esymm (squaredWeights s) j * x^(q+1-j) else 0) +
      (∑ j ∈ Finset.range (q+1+1), if j % 2 = 1 then esymm (squaredWeights s) j * x^(q+1-j) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases Nat.mod_two_eq_zero_or_one j with he | he <;> simp [he]
  rw [hs] at h
  exact add_left_cancel h.symm

lemma esymm_one (d : Fin q → ℝ) : esymm d 1 = ∑ a, d a := by
  classical
  simp [esymm, Finset.powersetCard_one, Finset.sum_map]

theorem charpoly_compressed_pos (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) :
    (compressed s).charpoly = oddCharpoly (squaredWeights s) := by
  obtain ⟨q, rfl⟩ : ∃ p, q = p+1 := ⟨q-1, by omega⟩
  have hn : 0 < esymm (squaredWeights s) 1 := esymm_pos _ (fun a => sq_pos_of_pos (hs a)) _ (by omega)
  have he : Layer1.normSq s = esymm (squaredWeights s) 1 := by
    simp [esymm_one, Layer1.normSq, squaredWeights, pow_two]
  apply Polynomial.funext
  intro x
  have hh := compressed_cofactor s x
  rw [cofactor_weighted_eval, he, Finset.mul_sum] at hh
  apply (mul_left_cancel₀ (ne_of_gt hn))
  rw [← hh]
  simp only [oddCharpoly, eval_finsetSum, apply_ite, eval_mul, eval_C, eval_pow, eval_X,
    eval_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjodd : j % 2 = 1
  · have hjq : j ≤ q+1 := by have := Finset.mem_range.mp hj; omega
    have hp : q+1+1-j = (q+1-j)+1 := by omega
    simp only [hjodd, if_true, hp, pow_succ]
    field_simp [ne_of_gt hn]
    <;> ring
  · simp [hjodd]
end CyclicPoint.AllRank
