/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_homog_update {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (x : Fin k → ℝ) (i : Fin (k + 1)) :
    homog (Function.update y i x) = (homog y).updateRow i (Fin.cons 1 x) := by
  ext j m
  by_cases h : j = i
  · subst j
    rw [Matrix.updateRow_self]
    simp [homog]
  · rw [Matrix.updateRow_ne h]
    simp [homog, h]

lemma fisher_bary_cramer {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (x : Fin k → ℝ) (i : Fin (k + 1)) :
    bary y x i = Matrix.cramer (homog y).transpose (Fin.cons 1 x) i / (homog y).det := by
  rw [bary, fisher_homog_update, Matrix.cramer_transpose_apply]

lemma fisher_bary_homog {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (hy : (homog y).det ≠ 0) (x : Fin k → ℝ) :
    (homog y).transpose *ᵥ bary y x = Fin.cons 1 x := by
  have h := Matrix.mulVec_cramer (homog y).transpose (Fin.cons 1 x)
  ext j
  have hj := congrFun h j
  simp only [Matrix.det_transpose, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct] at hj
  simp only [Matrix.mulVec, dotProduct, fisher_bary_cramer, ← mul_div_assoc,
    ← Finset.sum_div, hj]
  exact mul_div_cancel_left₀ _ hy

lemma fisher_bary_sum {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (hy : (homog y).det ≠ 0) (x : Fin k → ℝ) : ∑ i, bary y x i = 1 := by
  have h := congrFun (fisher_bary_homog y hy x) 0
  simpa [homog, Matrix.mulVec, dotProduct] using h

lemma fisher_bary_reconstruct {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (hy : (homog y).det ≠ 0) (x : Fin k → ℝ) : ∑ i, bary y x i • y i = x := by
  ext j
  have h := congrFun (fisher_bary_homog y hy x) j.succ
  simpa [homog, Matrix.mulVec, dotProduct, mul_comm] using h

lemma fisher_bary_combination {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (hy : (homog y).det ≠ 0) (c : Fin (k + 1) → ℝ) (hc : ∑ i, c i = 1) (j : Fin (k + 1)) :
    bary y (∑ i, c i • y i) j = c j := by
  have he : Fin.cons 1 (∑ i, c i • y i) = ∑ i, c i • (homog y) i := by
    ext m
    refine Fin.cases ?_ (fun m => ?_) m
    · simpa [homog] using hc.symm
    · simp [homog]
  rw [bary, fisher_homog_update, he, Matrix.det_updateRow_sum]
  exact mul_div_cancel_right₀ _ hy

lemma fisher_bary_injective {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ)
    (hy : (homog y).det ≠ 0) : Function.Injective (bary y) := by
  intro x z h
  rw [← fisher_bary_reconstruct y hy x, ← fisher_bary_reconstruct y hy z, h]

end Laminar
