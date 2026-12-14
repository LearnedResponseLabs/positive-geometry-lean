/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityExit

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fiberDensity_source_factor (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin 2 → ℝ) (t : ℝ) :
    w 0 / (w 0 - (∑ j, orientW w j) * fisherFlow (orientW w) (seedBary μ) t 0) =
      Real.exp ((∑ j, orientW w j) * t) := by
  let S := ∑ j, orientW w j
  have hden : w 0 - S * fisherFlow (orientW w) (seedBary μ) t 0 = w 0 * Real.exp (-S*t) := by
    change w 0 - S * (Real.exp (-S*t) * (0+w 0*rho S t)) = w 0 * Real.exp (-S*t)
    linear_combination -w 0 * fisher_rho_identity S t
  change w 0 / (w 0 - S * fisherFlow (orientW w) (seedBary μ) t 0) = Real.exp (S*t)
  rw [hden]
  apply (div_eq_iff (mul_ne_zero (ne_of_gt (hw 0)) (Real.exp_ne_zero _))).mpr
  calc
    w 0 = w 0 * (Real.exp (-S*t) * Real.exp (S*t)) := by rw [fisher_exp_cancel, mul_one]
    _ = _ := by ring

theorem fiberDensity_exit_time (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (ρ : ℝ) (i : Fin 4)
    (μ : Fin 2 → ℝ) (h0 : 0 < μ 0) (h1 : 0 < μ 1) (h2 : μ 0 + μ 1 < 1) :
    fiberDensity y w ρ i (fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) 0) =
      ρ * (faceArea y 0 / faceArea y i) * (w i / w 0) *
        Real.exp (3 * (∑ j, orientW w j) * exitTime w (seedBary μ)) := by
  unfold fiberDensity
  rw [fiberDensity_source_factor w hw μ]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

end Laminar
