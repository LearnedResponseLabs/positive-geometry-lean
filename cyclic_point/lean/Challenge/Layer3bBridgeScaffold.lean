/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3
theorem skew_top_invariant {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) :
    M * Q = Q * (Q.transpose * M * Q) := by sorry
theorem skew_compression {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (Q : Matrix (Fin n) (Fin r) ℝ) :
    (Q.transpose * M * Q).transpose = -(Q.transpose * M * Q) := by sorry
theorem invariant_gram_det {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Orthonormal Q) (hInv : M * Q = Q * B) :
    B.det ^ 2 = (Q.transpose * gram M * Q).det := by sorry
theorem plucker_unit {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) : dotProduct (pluckerOf Q) (pluckerOf Q) = 1 := by sorry
theorem skew_det_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) : 0 ≤ M.det := by sorry
theorem fullFrame_sign {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Orthonormal Q) : OneStrictSign Q := by sorry
theorem fullFrame_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    IsTopEigenspace A (1 : Matrix (Fin n) (Fin n) ℝ) := by sorry
theorem lineFrame_orthonormal {n r : ℕ} (g : Fin n → ℝ) (hg : g ≠ 0)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q) (hperp : columnsPerp g Q) :
    Orthonormal (lineFrame g Q) := by sorry
end CyclicPoint.Layer3
