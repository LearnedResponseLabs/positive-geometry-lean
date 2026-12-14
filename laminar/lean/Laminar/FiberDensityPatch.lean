/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityInverseJacobian
import Laminar.FiberDensityPreimage

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

theorem fiberMeasure_sinkPatch (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (B : Set (Fin 2 → ℝ)) (hB : MeasurableSet B)
    (hBT : B ⊆ paramTriangle) :
    fiberMeasure y w ρ (sinkPoint y j k '' B) =
      ∫⁻ β in B, ENNReal.ofReal (fiberDensity y w ρ i (β 0) * (2 * faceArea y i)) := by
  have hm := fiberDensity_exit_measurable y w
  have hF := fiberDensity_sinkPatch_measurable y hy i j k hi hj hk hij hik hjk B hB hBT
  have hJ : (∫⁻ β in B, ENNReal.ofReal |(fiberDensity_inverseDeriv w j k β).det|) =
      volume (fiberDensity_inverse w j k '' B) :=
    lintegral_abs_det_fderiv_eq_addHaar_image volume hB
      (fun β hβ => (fiberDensity_inverse_hasFDerivAt w hw j k hj hk hjk β (hBT hβ)).hasFDerivWithinAt)
      ((fiberDensity_inverse_injOn y hy w hw i j k hi hj hk hij hik hjk).mono hBT)
  unfold fiberMeasure
  rw [Measure.map_apply hm hF, seedMeasure, Measure.smul_apply, Measure.restrict_apply (hm hF),
    fiberDensity_patch_preimage y hy w hw i j k hi hj hk hij hik hjk B hBT, ← hJ]
  simp only [smul_eq_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hB
  intro β hβ
  dsimp only
  rw [fiberDensity_inverse_abs_det w hw i j k hi hj hk hij hik hjk β (hBT hβ),
    ← ENNReal.ofReal_mul (mul_nonneg hρ (mul_nonneg (by norm_num) (fiberDensity_faceArea_pos y hy 0).le))]
  congr 1
  unfold fiberDensity
  have hd := ne_of_gt (fiberDensity_inverse_domain w hw β (hBT hβ))
  field_simp [ne_of_gt (fiberDensity_faceArea_pos y hy i),ne_of_gt (hw 0),hd]
  <;> ring

/-- The pointwise density integrates to the already established face mass. -/
lemma fiberDensity_integral_face (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∫⁻ β in paramTriangle, ENNReal.ofReal (fiberDensity y w ρ i (β 0)*(2*faceArea y i))) =
      ENNReal.ofReal (ρ*faceArea y 0*(w i/sinkWeight w)) := by
  have hT : MeasurableSet paramTriangle := by
    change MeasurableSet {μ : Fin 2 → ℝ | 0 ≤ μ 0 ∧ 0 ≤ μ 1 ∧ μ 0+μ 1 ≤ 1}
    exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const))
  rw [← fiberMeasure_sinkPatch y hy w hw ρ hρ i j k hi hj hk hij hik hjk paramTriangle hT (by rfl),
    sinkPoint_image_paramTriangle y hy i j k hi hj hk hij hik hjk,
    fiberMeasure_sinkFace y hy w hw ρ hρ i hi]

end Laminar
