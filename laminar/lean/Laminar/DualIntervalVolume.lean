/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualBasic

noncomputable section
open Set MeasureTheory
namespace Laminar

/-- In one dimension the one-sided polar consists of two elementary inequalities. -/
lemma dual_interval_polar_mem (a b x : ℝ) (z : Fin 1 → ℝ) :
    z ∈ polarAt (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)])
      (fun _ => x) ↔ z 0 * (a-x) ≤ 1 ∧ z 0 * (b-x) ≤ 1 := by
  simp [polarAt, and_comm]

/-- Direct interval measurement, independent of the simplex and corner-volume proofs. -/
lemma dual_interval_polar_volume (a b x : ℝ) (hab : a < b) :
    volume (polarAt (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)])
      (fun _ => x)) =
      if a < x ∧ x < b then ENNReal.ofReal ((b-a)/((x-a)*(b-x))) else ⊤ := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  by_cases hx : a < x ∧ x < b
  · rw [if_pos hx]
    have hleft : 0 < x-a := sub_pos.mpr hx.1
    have hright : 0 < b-x := sub_pos.mpr hx.2
    have he : polarAt (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)])
        (fun _ => x) = e ⁻¹' Icc (-(1/(x-a))) (1/(b-x)) := by
      ext z
      rw [dual_interval_polar_mem]
      change _ ↔ -(1/(x-a)) ≤ z 0 ∧ z 0 ≤ 1/(b-x)
      constructor
      · rintro ⟨hl,hr⟩
        constructor
        · have h : (-1)/(x-a) ≤ z 0 := (div_le_iff₀ hleft).mpr (by nlinarith)
          simpa only [neg_div, one_div] using h
        · exact (le_div_iff₀ hright).mpr hr
      · rintro ⟨hl,hr⟩
        have hl' : -1 ≤ z 0 * (x-a) := (div_le_iff₀ hleft).mp (by simpa only [neg_div] using hl)
        have hr' := (le_div_iff₀ hright).mp hr
        constructor <;> nlinarith
    rw [he, hp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    congr 1
    field_simp [hleft.ne', hright.ne']
    ring
  · rw [if_neg hx]
    by_cases hxa : x ≤ a
    · have hsub : e ⁻¹' Iic (0 : ℝ) ⊆ polarAt
          (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)]) (fun _ => x) := by
        intro z hz
        change z 0 ≤ 0 at hz
        rw [dual_interval_polar_mem]
        constructor
        · exact (mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hxa)).trans (by norm_num)
        · exact (mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr (hxa.trans hab.le))).trans (by norm_num)
      have hm := measure_mono (μ := volume) hsub
      rw [hp.measure_preimage measurableSet_Iic.nullMeasurableSet, Real.volume_Iic] at hm
      exact top_le_iff.mp hm
    · have hax : a < x := lt_of_not_ge hxa
      have hbx : b ≤ x := le_of_not_gt (fun h => hx ⟨hax,h⟩)
      have hsub : e ⁻¹' Ici (0 : ℝ) ⊆ polarAt
          (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)]) (fun _ => x) := by
        intro z hz
        change 0 ≤ z 0 at hz
        rw [dual_interval_polar_mem]
        constructor
        · exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (hab.le.trans hbx))).trans (by norm_num)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hbx)).trans (by norm_num)
      have hm := measure_mono (μ := volume) hsub
      rw [hp.measure_preimage measurableSet_Ici.nullMeasurableSet, Real.volume_Ici] at hm
      exact top_le_iff.mp hm

/-- Strict interiority is exactly the finite-polar-volume condition for a nondegenerate interval. -/
lemma dual_interval_polar_finite_iff (a b x : ℝ) (hab : a < b) :
    volume (polarAt (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)])
      (fun _ => x)) < ⊤ ↔ a < x ∧ x < b := by
  rw [dual_interval_polar_volume a b x hab]
  split_ifs with hx <;> simp [hx]

/-- The frozen totalization gives zero at both endpoints and outside the interval. -/
lemma dual_interval_dualVolume (a b x : ℝ) (hab : a < b) :
    dualVolume (Set.range ![(fun _ : Fin 1 => a), (fun _ : Fin 1 => b)]) (fun _ => x) =
      if a < x ∧ x < b then (b-a)/((x-a)*(b-x)) else 0 := by
  rw [dualVolume, dual_interval_polar_volume a b x hab]
  split_ifs with hx
  · have hn : 0 ≤ (b-a)/((x-a)*(b-x)) :=
      div_nonneg (sub_nonneg.mpr hab.le) (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le))
    simp [ENNReal.toReal_ofReal hn]
  · simp

end Laminar
