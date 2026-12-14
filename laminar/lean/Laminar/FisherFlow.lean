/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_exp_cancel (S t : ℝ) : Real.exp (-S * t) * Real.exp (S * t) = 1 := by
  rw [← Real.exp_add]
  rw [show -S * t + S * t = 0 by ring, Real.exp_zero]

lemma fisher_rho_identity (S t : ℝ) :
    Real.exp (-S * t) * (1 + S * rho S t) = 1 := by
  by_cases h : S = 0
  · simp [rho, h]
  · rw [rho, if_neg h]
    convert fisher_exp_cancel S t using 1
    field_simp
    ring

lemma fisher_rho_deriv (S t : ℝ) : HasDerivAt (rho S) (Real.exp (S * t)) t := by
  by_cases h : S = 0
  · subst S
    change HasDerivAt (fun s : ℝ => rho 0 s) (Real.exp (0 * t)) t
    convert! hasDerivAt_id t using 1 <;> simp [rho] <;> rfl
  · have hd := ((((hasDerivAt_id t).const_mul S).exp).sub_const 1).div_const S
    change HasDerivAt (fun s => rho S s) _ t
    simpa [rho, h] using hd

theorem fisherFlow_solution (c lam : Fin 4 → ℝ) :
    (∀ t i, HasDerivAt (fun s => fisherFlow c lam s i) (c i - (∑ j, c j) * fisherFlow c lam t i) t) ∧
      fisherFlow c lam 0 = lam ∧
      (∑ i, lam i = 1 → ∀ t, ∑ i, fisherFlow c lam t i = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t i
    have hd := (((hasDerivAt_id t).const_mul (-(∑ j, c j))).exp).mul
      (((fisher_rho_deriv (∑ j, c j) t).const_mul (c i)).const_add (lam i))
    convert! hd using 1
    dsimp only [fisherFlow, id_eq]
    linear_combination -(c i) * fisher_exp_cancel (∑ j, c j) t
  · funext i
    simp [fisherFlow, rho]
  · intro hs t
    simp only [fisherFlow, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, hs]
    exact fisher_rho_identity (∑ j, c j) t

theorem fisherFlow_cartesian (y : Fin 4 → Fin 3 → ℝ) (c lam : Fin 4 → ℝ) (t : ℝ) :
    ∑ i, fisherFlow c lam t i • y i =
      if ∑ j, c j = 0 then ∑ i, lam i • y i + t • ∑ i, c i • y i
      else Real.exp (-(∑ j, c j) * t) • ∑ i, lam i • y i +
        (1 - Real.exp (-(∑ j, c j) * t)) • ∑ i, (c i / ∑ j, c j) • y i := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∑ j, c j = 0
  · simp [h, fisherFlow, rho, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [h, if_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hid := fisher_rho_identity (∑ j, c j) t
    unfold fisherFlow
    field_simp [h]
    simp only [neg_mul] at hid
    linear_combination (c i * y i k) * hid

lemma fisher_rho_nonneg (S t : ℝ) (ht : 0 ≤ t) : 0 ≤ rho S t := by
  by_cases h : S = 0
  · simpa [rho, h] using ht
  rw [rho, if_neg h]
  rcases lt_or_gt_of_ne h with hn | hp
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le ht))) hn.le
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hp.le ht))) hp.le

theorem fisherFlow_source_pos (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (lam : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i)
    (t : ℝ) (ht : 0 ≤ t) :
    0 < fisherFlow (orientW w) lam t 0 := by
  unfold fisherFlow
  apply mul_pos (Real.exp_pos _)
  exact add_pos_of_pos_of_nonneg (hlam 0)
    (mul_nonneg (by simpa [orientW] using (hw 0).le) (fisher_rho_nonneg _ _ ht))

end Laminar
