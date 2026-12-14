/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsDefs
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n k : ℕ}

theorem simplexForm_eq_sign_mul (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) :
    simplexForm y x = (SignType.sign (homog y).det : ℝ) * signedForm y x := by
  have hs : (homog y).det / |(homog y).det| = (SignType.sign (homog y).det : ℝ) := by
    rcases lt_trichotomy (homog y).det 0 with h | h | h
    · simp [abs_of_neg h, sign_eq_neg_one_iff.mpr h, ne_of_lt h]
    · simp [h]
    · simp [abs_of_pos h, sign_eq_one_iff.mpr h, ne_of_gt h]
  rw [← hs]
  simp only [simplexForm, signedForm, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem simplexForm_eq_bary (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) :
    simplexForm y x =
      1 / (|(homog y).det| * ∏ i, ((homog (Function.update y i x)).det / (homog y).det)) := by
  unfold simplexForm
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hd : (homog y).det = 0
  · simp [hd]
  by_cases hp : (∏ i, (homog (Function.update y i x)).det) = 0
  · simp [hp]
  field_simp


theorem simplexForm_three (y : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    simplexForm y x = |(homog y).det| ^ 3 / ∏ i, (homog (Function.update y i x)).det := by
  unfold simplexForm
  by_cases hd : (homog y).det = 0
  · simp [hd]
  by_cases hp : (∏ i, (homog (Function.update y i x)).det) = 0
  · simp [hp]
  apply (div_eq_iff (mul_ne_zero (abs_ne_zero.mpr hd) hp)).2
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hp]
  rcases le_total 0 (homog y).det with h | h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_nonpos h]; ring

theorem simplexForm_pos (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) : 0 < simplexForm y x := by
  rw [simplexForm_eq_bary]
  exact one_div_pos.mpr (mul_pos (abs_pos.mpr hD) (Finset.prod_pos fun i _ => hx i))

end Laminar
