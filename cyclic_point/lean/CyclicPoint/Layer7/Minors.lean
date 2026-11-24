/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer7

theorem signMatrix_det (q : ℕ) : (signMatrix q).det = if q % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2*m := ⟨q/2, by omega⟩
    rw [← PG.LinearAlgebra.pf_sq _ (Layer4.signMatrix_isAlt _), Layer4.signMatrix_pf]
    norm_num
  · have he : Odd q := Nat.odd_iff.mpr (by omega)
    have hd := congrArg Matrix.det (Layer1.signSkew q)
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, he.neg_one_pow] at hd
    linarith

theorem principal_minor {q : ℕ} (s : Fin q → ℝ) (J : Finset (Fin q)) :
    ((weightedSign s).submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).det =
      if J.card % 2 = 0 then ∏ a ∈ J, s a ^ 2 else 0 := by
  classical
  let e := J.orderEmbOfFin rfl
  have hm : (weightedSign s).submatrix e e =
      Matrix.diagonal (s ∘ e) * signMatrix J.card * Matrix.diagonal (s ∘ e) := by
    rw [← Layer4.signMatrix_submatrix e e.strictMono]
    ext a b
    simp [weightedSign, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, signMatrix_det]
  split_ifs with h
  · rw [mul_one, ← pow_two, ← Finset.prod_pow]
    rw [← Finset.prod_coe_sort J (fun a => s a ^ 2)]
    exact Fintype.prod_equiv (J.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)
  · ring

end CyclicPoint.Layer7
