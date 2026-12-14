/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityJacobian

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

def fiberDensity_inverseDeriv (w : Fin 4 → ℝ) (j k : Fin 4) (β : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  fiberDensity_projectiveDeriv (fiberDensity_inverseMatrix w j k) (fiberDensity_inverseOffset w k)
    (w 0) (∑ n, orientW w n) β

lemma fiberDensity_inverse_hasFDerivAt (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k)
    (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    HasFDerivAt (fiberDensity_inverse w j k) (fiberDensity_inverseDeriv w j k β) β := by
  rw [fiberDensity_inverse_projective w j k hj hk hjk]
  exact fiberDensity_projective_hasFDerivAt _ _ _ _ _ (ne_of_gt (fiberDensity_inverse_domain w hw β hβ))

lemma fiberDensity_inverse_numerator (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    |w 0 * (fiberDensity_inverseMatrix w j k).det + (∑ n, orientW w n) *
      (fiberDensity_inverseOffset w k 0 * fiberDensity_inverseMatrix w j k 1 1 -
        fiberDensity_inverseMatrix w j k 0 1 * fiberDensity_inverseOffset w k 1)| = (w 0)^2*w i := by
  rw [fiberDensity_orient_sum]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [fiberDensity_inverseMatrix,fiberDensity_inverseOffset,Matrix.det_fin_two,sinkWeight]
  all_goals ring_nf
  all_goals simp [abs_mul,abs_pow,abs_of_pos (hw 0),abs_of_pos (hw 1),abs_of_pos (hw 2),abs_of_pos (hw 3)]

lemma fiberDensity_inverse_abs_det (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (hβ : β ∈ paramTriangle) :
    |(fiberDensity_inverseDeriv w j k β).det| =
      (w i/w 0) * (w 0 / (w 0 - (∑ n, orientW w n)*β 0))^3 := by
  have hd := fiberDensity_inverse_domain w hw β hβ
  unfold fiberDensity_inverseDeriv
  rw [fiberDensity_projective_det _ _ _ _ _ (ne_of_gt hd), abs_div, abs_pow,
    abs_of_pos hd, fiberDensity_inverse_numerator w hw i j k hi hj hk hij hik hjk]
  field_simp [ne_of_gt (hw 0)]
  <;> ring

end Laminar
