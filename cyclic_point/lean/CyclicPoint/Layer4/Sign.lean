/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer4.Defs
import PG.LinearAlgebra.Pfaffian.Basic
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer4

lemma signMatrix_submatrix {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    (signMatrix n).submatrix f f = signMatrix k := by
  ext i j
  simp only [Matrix.submatrix_apply, signMatrix, hf.lt_iff_lt]

theorem signMatrix_pf (m : ℕ) : pf (signMatrix (2*m)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pf_expand]
    simp_rw [signMatrix_submatrix _ (pfDelete_strictMono _), ih, mul_one]
    have h : ∀ j : Fin (2*m+1), signMatrix (2*(m+1)) 0 (pfPartner j) = 1 := by
      intro j
      have hj : (0 : Fin (2*(m+1))) < pfPartner j := by
        change 0 < j.val + 1
        omega
      simp [signMatrix, hj]
    simp_rw [h, mul_one]
    rw [Fin.sum_neg_one_pow]
    simp

end CyclicPoint.Layer4
