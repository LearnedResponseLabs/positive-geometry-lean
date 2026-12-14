/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsRows
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_cramer_rows (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) :
    ∑ i, (homog (Function.update y i x)).det • (homog y) i = (homog y).det • Fin.cons 1 x := by
  have h := Matrix.mulVec_cramer (homog y).transpose (Fin.cons 1 x)
  ext j
  simpa [Matrix.mulVec, dotProduct, Matrix.cramer_transpose_apply, Matrix.det_transpose, ← forms_homog_update, mul_comm] using congrFun h j

lemma forms_bary_rows (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hd : (homog y).det ≠ 0) :
    ∑ i, ((homog (Function.update y i x)).det / (homog y).det) • (homog y) i = Fin.cons 1 x := by
  simp_rw [div_eq_mul_inv, mul_comm _ (homog y).det⁻¹, mul_smul]
  rw [← Finset.smul_sum, forms_cramer_rows, smul_smul, inv_mul_cancel₀ hd, one_smul]

lemma forms_bary_sum (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hd : (homog y).det ≠ 0) :
    ∑ i, (homog (Function.update y i x)).det / (homog y).det = 1 := by
  simpa [homog] using congrFun (forms_bary_rows y x hd) 0

lemma forms_bary_point (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hd : (homog y).det ≠ 0) :
    ∑ i, ((homog (Function.update y i x)).det / (homog y).det) • y i = x := by
  ext j
  simpa [homog] using congrFun (forms_bary_rows y x hd) j.succ

lemma forms_det_update_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i l : ι) (h : i ≠ l) (u : ι → ℝ) :
    ((A.updateRow i u).updateRow l (A i)).det = -(A.updateRow l u).det := by
  have he : (A.updateRow i u).updateRow l (A i) =
      (A.updateRow l u).submatrix (Equiv.swap i l) id := by
    ext j t
    by_cases hi : j = i
    · subst j; simp [Matrix.updateRow_apply, h]
    by_cases hl : j = l
    · subst j; simp [Matrix.updateRow_apply, h]
    · simp [Matrix.updateRow_apply, hi, hl, Equiv.swap_apply_of_ne_of_ne hi hl]
  rw [he, Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp

lemma forms_det_double_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i l : ι) (h : i ≠ l) (u : ι → ℝ) (v : ι → ℝ) :
    ((A.updateRow i u).updateRow l (∑ j, v j • A j)).det =
      v l * (A.updateRow i u).det - v i * (A.updateRow l u).det := by
  have hs : ((A.updateRow i u).updateRow l (∑ j, v j • A j)).det =
      ∑ j, v j * ((A.updateRow i u).updateRow l (A j)).det := by
    calc
      _ = ∑ j, ((A.updateRow i u).updateRow l (v j • A j)).det := by
        exact Matrix.detRowAlternating.map_update_sum _ _ _ _
      _ = _ := Finset.sum_congr rfl (fun j _ => Matrix.det_updateRow_smul _ _ _ _)
  rw [hs, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hz : ∑ j ∈ Finset.univ.erase i, v j * ((A.updateRow i u).updateRow l (A j)).det =
      v l * (A.updateRow i u).det := by
    rw [Finset.sum_eq_single l]
    · rw [← Matrix.updateRow_ne (M := A) (b := u) h.symm, Matrix.updateRow_eq_self]
    · intro j hj hjl
      have hji := (Finset.mem_erase.mp hj).1
      rw [← Matrix.updateRow_ne (M := A) (b := u) hji, Matrix.det_updateRow_eq_zero hjl, mul_zero]
    · simp [h.symm]
  rw [hz, forms_det_update_swap A i l h u]
  ring

lemma forms_det_double (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ)
    (hd : (homog y).det ≠ 0) (i l : Fin (k + 1)) (h : i ≠ l) :
    (homog (Function.update (Function.update y i w) l x)).det =
      (homog y).det *
        (((homog (Function.update y i w)).det / (homog y).det) *
          ((homog (Function.update y l x)).det / (homog y).det) -
         ((homog (Function.update y l w)).det / (homog y).det) *
          ((homog (Function.update y i x)).det / (homog y).det)) := by
  rw [forms_homog_update, forms_homog_update, ← forms_bary_rows y x hd,
    forms_det_double_sum _ i l h]
  simp_rw [← forms_homog_update]
  field_simp
end Laminar
