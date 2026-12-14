/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualDefs

noncomputable section
open Set MeasureTheory
namespace Laminar

/-- The closed version of the region-between formula, including both graphs. -/
theorem dual_volume_region_cc {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f g : α → ℝ} {s : Set α} (hf : Measurable f) (hg : Measurable g)
    (hs : MeasurableSet s) :
    μ.prod volume {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ∫⁻ t in s, ENNReal.ofReal (g t - f t) ∂μ := by
  rw [Measure.prod_apply (measurableSet_region_between_cc hf hg hs)]
  have he : (fun x => volume (Prod.mk x ⁻¹'
      {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)})) =
      s.indicator (fun t => ENNReal.ofReal (g t - f t)) := by
    funext t
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      have he : Prod.mk t ⁻¹' {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
          Icc (f t) (g t) := by ext; simp [ht]
      rw [he, Real.volume_Icc]
    · simp [ht]
  rw [he, lintegral_indicator hs]

/-- The parameter triangle is the closed region below the line of slope minus one. -/
theorem volume_paramTriangle : volume paramTriangle = ENNReal.ofReal (1 / 2) := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1 - p.1)}
  have hR : MeasurableSet R := measurableSet_region_between_cc measurable_const
    (by fun_prop) measurableSet_Icc
  have he : paramTriangle = MeasurableEquiv.finTwoArrow ⁻¹' R := by
    ext w
    simp only [paramTriangle, R, mem_setOf_eq, mem_preimage,
      MeasurableEquiv.finTwoArrow_apply, mem_Icc]
    constructor
    · rintro ⟨h0, h1, hsum⟩
      exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h0, _⟩, h1, hsum⟩
      exact ⟨h0, h1, by linarith⟩
  rw [he, (volume_preserving_finTwoArrow ℝ).measure_preimage hR.nullMeasurableSet]
  change (volume.prod volume) R = _
  rw [dual_volume_region_cc volume measurable_const (by fun_prop) measurableSet_Icc]
  simp only [sub_zero]
  have hi : IntegrableOn (fun t : ℝ => 1 - t) (Icc 0 1) :=
    (continuous_const.sub continuous_id).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t) intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    norm_num
  · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by
      exact sub_nonneg.mpr ht.2)

end Laminar
