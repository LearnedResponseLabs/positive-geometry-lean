/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsBasic
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_det_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1))) :
    (homog (y ∘ σ)).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (homog y).det := by
  exact Matrix.det_permute σ (homog y)

lemma forms_update_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 1)) (x : Fin k → ℝ) :
    Function.update (y ∘ σ) i x = Function.update y (σ i) x ∘ σ := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.comp_def, h, σ.injective.ne h]

lemma forms_prod_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1)))
    (x : Fin k → ℝ) :
    (∏ i, (homog (Function.update (y ∘ σ) i x)).det) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ (k + 1) * ∏ i, (homog (Function.update y i x)).det := by
  simp_rw [forms_update_perm, forms_det_perm]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp σ (fun i => (homog (Function.update y i x)).det)

lemma forms_perm_sign_cases (σ : Equiv.Perm (Fin (k + 1))) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; simp [h]
  · right; simp [h]

theorem simplexForm_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1))) (x : Fin k → ℝ) :
    simplexForm (y ∘ σ) x = simplexForm y x := by
  unfold simplexForm
  rw [forms_det_perm, forms_prod_perm, mul_pow, abs_mul]
  rcases forms_perm_sign_cases σ with h | h
  · simp [h]
  · rw [h]
    simp only [abs_neg, abs_one, one_mul]
    rw [mul_left_comm (|(homog y).det|), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

theorem signedForm_perm (y : Fin (k + 1) → Fin k → ℝ) (σ : Equiv.Perm (Fin (k + 1))) (x : Fin k → ℝ) :
    signedForm (y ∘ σ) x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * signedForm y x := by
  unfold signedForm
  rw [forms_det_perm, forms_prod_perm, mul_pow, pow_succ]
  rcases forms_perm_sign_cases σ with h | h
  · simp [h]
  · rw [h, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]
    simp [div_neg]
end Laminar
