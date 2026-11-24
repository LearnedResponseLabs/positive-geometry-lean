/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Evaluation
import Mathlib.Analysis.Matrix.Order
noncomputable section
open scoped BigOperators Matrix MatrixOrder
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

/-- Every full row frame is an invertible row change of an orthonormal frame. -/
lemma normalize_rows {n r : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ) (hZ : FullRowRank Z) :
    ∃ (Q : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      Orthonormal Q ∧ R.det ≠ 0 ∧ Z = R*Q.transpose := by
  classical
  have hG : (Z*Z.transpose).PosDef := by
    simpa using Matrix.PosDef.mul_conjTranspose_self Z hZ
  obtain ⟨B,hB,hGram⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hG.isStrictlyPositive
  have hGram' : Z*Z.transpose = B.transpose*B := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hGram
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hi : B*B⁻¹=1 := Matrix.mul_nonsing_inv B hd
  have hi' : B⁻¹*B=1 := Matrix.nonsing_inv_mul B hd
  refine ⟨Z.transpose*B⁻¹,B.transpose,?_,?_,?_⟩
  · change (Z.transpose*B⁻¹).transpose*(Z.transpose*B⁻¹)=1
    calc
      _ = B⁻¹.transpose * (Z*Z.transpose) * B⁻¹ := by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
      _ = (B*B⁻¹).transpose*(B*B⁻¹) := by rw [hGram']; simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hi]; simp
  · simpa only [Matrix.det_transpose] using isUnit_iff_ne_zero.mp hd
  · calc
      _ = (B⁻¹*B).transpose*Z := by rw [hi']; simp
      _ = _ := by simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

lemma formEval_eq_zero_of_not_fullRank {n r : ℕ} (α : Bases n r → ℝ)
    (Z : Matrix (Fin r) (Fin n) ℝ) (hZ : ¬FullRowRank Z) : formEval α Z = 0 := by
  apply Finset.sum_eq_zero
  intro I _
  have hi : plucker Z I = 0 := by
    by_contra hh
    exact hZ (Layer5.fullRank_of_minor Z (TP.index I) hh)
  rw [hi,mul_zero]

end CyclicPoint.Layer8
