/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityExit
import Laminar.FisherSection
import Laminar.DualVolume

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fiberDensity_bary_continuous (y : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    Continuous (fun x => bary y x i) := by
  simp only [bary, fisher_homog_update]
  fun_prop

lemma fiberDensity_exit_measurable (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) :
    Measurable (exitPoint y w) := by
  unfold exitPoint fisherFlow exitTime exitRatio rho seedBary
  split_ifs <;> fun_prop

lemma fiberDensity_sinkFace_closed (y : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    IsClosed (sinkFace y i) := by
  change IsClosed ({x | ∀ j, 0 ≤ bary y x j} ∩ {x | bary y x i = 0})
  apply IsClosed.inter
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (fiberDensity_bary_continuous y j)
  · exact isClosed_eq (fiberDensity_bary_continuous y i) continuous_const

theorem fiberMeasure_sinkFace (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : Fin 4) (hi : i ≠ 0) :
    fiberMeasure y w ρ (sinkFace y i) = ENNReal.ofReal (ρ * faceArea y 0 * (w i / sinkWeight w)) := by
  have hm := fiberDensity_exit_measurable y w
  have hF := (fiberDensity_sinkFace_closed y i).measurableSet
  unfold fiberMeasure
  rw [Measure.map_apply hm hF, seedMeasure, Measure.smul_apply,
    Measure.restrict_apply (hm hF)]
  have he : exitPoint y w ⁻¹' sinkFace y i ∩ paramTriangle =
      {μ | μ ∈ paramTriangle ∧ sectionPoint y 0 μ ∈ catchment y w i} := by
    ext μ
    constructor
    · rintro ⟨hx,hμ⟩
      exact ⟨hμ, (exitPoint_mem_sinkFace_iff y hy w hw μ hμ i hi).mp hx⟩
    · rintro ⟨hμ,hx⟩
      exact ⟨(exitPoint_mem_sinkFace_iff y hy w hw μ hμ i hi).mpr hx,hμ⟩
  rw [he, section_share y hy w hw i hi 0 (by norm_num) (by norm_num), volume_paramTriangle]
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul (div_nonneg (hw i).le (fisher_sinkWeight_pos w hw).le),
    ← ENNReal.ofReal_mul (mul_nonneg hρ (mul_nonneg (by norm_num) (fiberDensity_faceArea_pos y hy 0).le))]
  congr 1
  ring

theorem avgFiberDensity_eq (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y w ρ i = ρ * (faceArea y 0 / faceArea y i) * (w i / sinkWeight w) := by
  unfold avgFiberDensity
  rw [fiberMeasure_sinkFace y hy w hw ρ hρ i hi,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hρ (fiberDensity_faceArea_pos y hy 0).le)
      (div_nonneg (hw i).le (fisher_sinkWeight_pos w hw).le))]
  ring

theorem avgFiberDensity_area_weights (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y (faceArea y) ρ i = faceArea y 0 / sinkWeight (faceArea y) * ρ := by
  rw [avgFiberDensity_eq y hy (faceArea y) (fiberDensity_faceArea_pos y hy) ρ hρ i hi]
  field_simp [ne_of_gt (fiberDensity_faceArea_pos y hy i)]

theorem avgFiberDensity_lt_seed (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y (faceArea y) ρ i < ρ := by
  rw [avgFiberDensity_area_weights y hy ρ hρ.le i hi]
  have hW := fisher_sinkWeight_pos (faceArea y) (fiberDensity_faceArea_pos y hy)
  have hlt : faceArea y 0 / sinkWeight (faceArea y) < 1 :=
    (div_lt_one hW).mpr (source_area_lt y hy)
  simpa using mul_lt_mul_of_pos_right hlt hρ

end Laminar
