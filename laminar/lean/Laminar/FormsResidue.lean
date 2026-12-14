/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsRows
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {n k : ℕ}

theorem residueFn_clear (F : Fin k → Fin k → ℝ) (a x : Fin k → ℝ)
    (hx : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F x)).det ≠ 0) :
    (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F x)).det * simplexForm (Fin.snoc (α := fun _ => Fin k → ℝ) F a) x =
      residueFn F a x := by
  unfold simplexForm residueFn
  rw [Fin.prod_univ_castSucc, forms_update_snoc_last]
  rw [← mul_assoc, mul_comm _ (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F x)).det]
  rw [← mul_div_assoc]
  exact mul_div_mul_left _ _ hx

theorem residueFn_on_face (F : Fin k → Fin k → ℝ) (a : Fin k → ℝ) (μ : Fin k → ℝ) (hμ : ∑ i, μ i = 1) :
    residueFn F a (∑ i, μ i • F i) =
      (SignType.sign (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det : ℝ) / ∏ i, μ i := by
  unfold residueFn
  simp_rw [forms_det_face F a μ hμ]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let D := (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det
  change D ^ (k + 1) / (|D| * ((∏ i, μ i) * D ^ k)) = (SignType.sign D : ℝ) / ∏ i, μ i
  by_cases hd : D = 0
  · simp [hd]
  have hs : D / |D| = (SignType.sign D : ℝ) := by
    rcases lt_trichotomy D 0 with h | h | h
    · simp [abs_of_neg h, sign_neg h, h.ne]
    · simp [h]
    · simp [abs_of_pos h, sign_pos h, h.ne']
  rw [← hs, pow_succ]
  calc
    _ = (D ^ k * D) / (D ^ k * (|D| * ∏ i, μ i)) := by congr 1; ring
    _ = D / (|D| * ∏ i, μ i) := mul_div_mul_left _ _ (pow_ne_zero k hd)
    _ = _ := by rw [div_div]


theorem residueFn_cancel (F : Fin k → Fin k → ℝ) (a b : Fin k → ℝ) (μ : Fin k → ℝ) (hμ : ∑ i, μ i = 1)
    (hab : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F b)).det < 0) :
    residueFn F a (∑ i, μ i • F i) + residueFn F b (∑ i, μ i • F i) = 0 := by
  rw [residueFn_on_face F a μ hμ, residueFn_on_face F b μ hμ]
  rcases mul_neg_iff.mp hab with h | h
  · simp [sign_pos h.1, sign_neg h.2, neg_div]
  · simp [sign_neg h.1, sign_pos h.2, neg_div]

end Laminar
