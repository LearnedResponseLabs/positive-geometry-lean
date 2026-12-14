/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_fderiv (c lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) (u : Fin 4 → ℝ) :
    fderiv ℝ (orientedBarrier c) lam u = ∑ i, c i * u i / lam i := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hasFDerivAt_apply i lam).log (ne_of_gt (hpos i))).const_mul (c i))
  rw [show orientedBarrier c = (fun x => ∑ i, c i * Real.log (x i)) from rfl, h.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fisher_gradient (c lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) (hsum : ∑ i, lam i = 1) :
    (∑ i, (c i - (∑ j, c j) * lam i) = 0) ∧
      (∀ u : Fin 4 → ℝ, ∑ i, u i = 0 →
        fisherMetric lam (fun i => c i - (∑ j, c j) * lam i) u = fderiv ℝ (orientedBarrier c) lam u) ∧
      ∀ V : Fin 4 → ℝ, ∑ i, V i = 0 →
        (∀ u : Fin 4 → ℝ, ∑ i, u i = 0 → fisherMetric lam V u = fderiv ℝ (orientedBarrier c) lam u) →
          V = fun i => c i - (∑ j, c j) * lam i := by
  have htan : ∑ i, (c i - (∑ j, c j) * lam i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, sub_self]
  have hrep : ∀ u : Fin 4 → ℝ, ∑ i, u i = 0 →
      fisherMetric lam (fun i => c i - (∑ j, c j) * lam i) u =
        fderiv ℝ (orientedBarrier c) lam u := by
    intro u hu
    rw [fisher_fderiv c lam hpos u]
    unfold fisherMetric
    calc
      _ = ∑ i, (c i * u i / lam i - (∑ j, c j) * u i) := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [ne_of_gt (hpos i)]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_zero, sub_zero]
  refine ⟨htan, hrep, ?_⟩
  intro V hV hVr
  let d : Fin 4 → ℝ := fun i => V i - (c i - (∑ j, c j) * lam i)
  have hd : ∑ i, d i = 0 := by simp only [d, Finset.sum_sub_distrib, hV, htan, sub_self]
  have hz : ∑ i, (d i)^2 / lam i = 0 := by
    have he := (hVr d hd).trans (hrep d hd).symm
    have hh : (∑ i, (d i)^2 / lam i) =
        fisherMetric lam V d - fisherMetric lam (fun i => c i - (∑ j, c j) * lam i) d := by
      rw [fisherMetric, fisherMetric, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [d]
      ring
    rw [hh, he, sub_self]
  have hnon : ∀ i ∈ Finset.univ, 0 ≤ (d i)^2 / lam i :=
    fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hpos i))
  have each := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hz
  funext i
  have hi : d i = 0 := by
    have := (div_eq_zero_iff).mp (each i (Finset.mem_univ i))
    rcases this with h | h
    · exact sq_eq_zero_iff.mp h
    · exact False.elim ((ne_of_gt (hpos i)) h)
  exact sub_eq_zero.mp hi

end Laminar
