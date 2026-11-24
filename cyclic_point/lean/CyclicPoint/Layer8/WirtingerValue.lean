/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.CompressionValues
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma firstColumns_orthonormal {n d r : ℕ} (U : Matrix (Fin n) (Fin d) ℝ)
    (hU : Orthonormal U) (h : r≤d) : Orthonormal (firstColumns U h) := by
  ext i j
  have hh := congrFun (congrFun hU (Fin.castLE h i)) (Fin.castLE h j)
  simpa only [firstColumns,Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
    id_eq,Matrix.one_apply,Fin.castLE_inj] using hh

lemma gram_rowChange {n r : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) :
    ((R*Z)*(R*Z).transpose).det = R.det^2 * (Z*Z.transpose).det := by
  have he : (R*Z)*(R*Z).transpose = R*(Z*Z.transpose)*R.transpose := by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

lemma wirtinger_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm : 2*m≤n)
    (Z : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (formEval (powerForm A m) Z)^2 ≤ (∏ a ∈ Finset.range m, σ a)^2 * (Z*Z.transpose).det := by
  by_cases hz : FullRowRank Z
  · obtain ⟨Q,R,hQ,hR,rfl⟩ := normalize_rows Z hz
    rw [formEval_rowChange,gram_rowChange,mul_pow,Matrix.transpose_transpose,hQ,Matrix.det_one,mul_one]
    have hh := orthonormal_wirtinger_bound A hA U σ hU hm Q hQ
    nlinarith [sq_nonneg R.det]
  · rw [formEval_eq_zero_of_not_fullRank _ Z hz,zero_pow (by decide : 2≠0)]
    apply mul_nonneg (sq_nonneg _)
    rw [Layer5.gram_plucker]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma firstColumns_attains {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm : 2*m≤n) :
    Attains (powerForm A m) (∏ a ∈ Finset.range m, σ a) (firstColumns U hm).transpose := by
  have hQ := firstColumns_orthonormal U hU.1 hm
  refine ⟨Layer5.orthonormal_fullRank _ hQ,?_⟩
  rw [powerForm_eval_sq A hA,Matrix.transpose_transpose,
    first_compression A U σ hU.1 hU.2.1 hm,hQ,Matrix.det_one,mul_one,
    pairBlock_det,Finset.prod_pow]

theorem wirtinger_value {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin N) (Fin N) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm : 2*m≤N) :
    IsComass (powerForm A m) (∏ a ∈ Finset.range m, σ a) ∧
      Attains (powerForm A m) (∏ a ∈ Finset.range m, σ a) (firstColumns U hm).transpose := by
  have ha := firstColumns_attains A hA U σ hU hm
  refine ⟨⟨?_,wirtinger_bound A hA U σ hU hm,⟨_,ha⟩⟩,ha⟩
  exact Finset.prod_nonneg (fun a ha => hU.2.2.1 a (by have := Finset.mem_range.mp ha; omega))

end CyclicPoint.Layer8
