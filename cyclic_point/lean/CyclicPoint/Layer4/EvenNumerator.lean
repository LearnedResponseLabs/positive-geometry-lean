/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Square
import CyclicPoint.Layer4.Weighted
import CyclicPoint.Layer4.Total
import CyclicPoint.Layer3.Algebra
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer4

lemma signMatrix_isAlt (n : ℕ) : IsAlt (signMatrix n) := by
  exact ⟨Layer1.signSkew n, fun i => by simp [signMatrix]⟩

lemma weightedSign_isAlt {n : ℕ} (s : Fin n → ℝ) : IsAlt (weightedSign s) := by
  simpa only [weightedSign, Matrix.diagonal_transpose] using
    isAlt_congr (signMatrix n) (signMatrix_isAlt n) (Matrix.diagonal s)

lemma even_pf_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    pf (X * weightedSign s * X.transpose) =
      ∑ I : Bases n (2*m), coefficient s I * plucker X I := by
  rw [pf_rect X _ (weightedSign_isAlt s)]
  apply Finset.sum_congr rfl
  intro I _
  rw [weightedSign_pf_minor]
  exact mul_comm _ _

theorem even_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m), coefficient s I * plucker X I)^2 =
      (X * weightedSign s * X.transpose).det := by
  rw [← even_pf_numerator]
  exact pf_sq _ (isAlt_congr _ (weightedSign_isAlt s) X)

theorem even_numerator_quadratic {n m : ℕ} (s : Fin n → ℝ)
    (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m), coefficient s I * plucker X I)^2 =
      ∑ I : Bases n (2*m), ∑ J : Bases n (2*m),
        plucker X I * Layer1.compound (weightedSign s) I J * plucker X J := by
  rw [even_numerator, Layer3.cauchyBinet_bases]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  have h : (X * weightedSign s).submatrix id (TP.index J) =
      X * (weightedSign s).submatrix id (TP.index J) := by
    ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [h, Layer3.cauchyBinet_bases, Finset.sum_mul]
  have ht : (X.transpose.submatrix (TP.index J) id).det = plucker X J :=
    Matrix.det_transpose _
  rw [ht]
  change (∑ I : Bases n (2*m), plucker X I * Layer1.compound (weightedSign s) I J * plucker X J) = _
  rfl

theorem even_numerator_unweighted {n m : ℕ} (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (PG.total (bases n (2*m)) (TP.maxMinor X))^2 =
      (X * signMatrix n * X.transpose).det := by
  simpa [total_eq_sum_plucker, coefficient, weightedSign] using
    even_numerator (fun _ => 1) X
end CyclicPoint.Layer4
