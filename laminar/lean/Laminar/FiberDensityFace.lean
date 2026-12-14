/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityMeasure

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fiberDensity_sink_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) (l : Fin 4) :
    bary y (sinkPoint y j k β) l =
      if l = 0 then β 0 else if l = j then β 1 else if l = k then 1-β 0-β 1 else 0 := by
  let c : Fin 4 → ℝ := fun l =>
    if l = 0 then β 0 else if l = j then β 1 else if l = k then 1-β 0-β 1 else 0
  have hc : ∑ l, c l = 1 := by
    rw [fisher_sum_four c i j k hi hj hk hij hik hjk]
    simp [c, hi, hj, hk, hij, hik, hjk, Ne.symm hjk]
  have hp : ∑ l, c l • y l = sinkPoint y j k β := by
    rw [fisher_sum_four (fun l => c l • y l) i j k hi hj hk hij hik hjk]
    simp [c, hi, hj, hk, hij, hik, hjk, Ne.symm hjk, sinkPoint]
  rw [← hp]
  exact fisher_bary_combination y hy c hc l

lemma fiberDensity_sink_inverse (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 3 → ℝ) (hx : x ∈ sinkFace y i) :
    sinkPoint y j k ![bary y x 0, bary y x j] = x := by
  have hs : bary y x 0 + bary y x i + bary y x j + bary y x k = 1 := by
    rw [← fisher_sum_four (bary y x) i j k hi hj hk hij hik hjk]
    exact fisher_bary_sum y hy x
  have hk' : bary y x k = 1 - bary y x 0 - bary y x j := by rw [hx.2] at hs; linarith
  calc
    _ = ∑ l, bary y x l • y l := by
      rw [fisher_sum_four (fun l => bary y x l • y l) i j k hi hj hk hij hik hjk]
      simp [sinkPoint, hx.2, hk']
    _ = x := fisher_bary_reconstruct y hy x

lemma fiberDensity_sink_parameters (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (β : Fin 2 → ℝ) :
    (![bary y (sinkPoint y j k β) 0, bary y (sinkPoint y j k β) j] : Fin 2 → ℝ) = β := by
  ext l
  fin_cases l <;> simp [fiberDensity_sink_bary y hy i j k hi hj hk hij hik hjk, hj]

theorem sinkPoint_image_paramTriangle (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (i j k : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sinkPoint y j k '' paramTriangle = sinkFace y i := by
  ext x
  constructor
  · rintro ⟨β, hβ, rfl⟩
    constructor
    · intro l
      rw [fiberDensity_sink_bary y hy i j k hi hj hk hij hik hjk]
      split_ifs
      · exact hβ.1
      · exact hβ.2.1
      · linarith [hβ.2.2]
      · exact le_rfl
    · simp [fiberDensity_sink_bary y hy i j k hi hj hk hij hik hjk, hi, hij, hik]
  · intro hx
    have hs : bary y x 0 + bary y x i + bary y x j + bary y x k = 1 := by
      rw [← fisher_sum_four (bary y x) i j k hi hj hk hij hik hjk]
      exact fisher_bary_sum y hy x
    refine ⟨![bary y x 0, bary y x j], ?_, fiberDensity_sink_inverse y hy i j k hi hj hk hij hik hjk x hx⟩
    change 0 ≤ bary y x 0 ∧ 0 ≤ bary y x j ∧ bary y x 0 + bary y x j ≤ 1
    exact ⟨hx.1 0, hx.1 j, by have := hx.1 k; rw [hx.2] at hs; linarith⟩

lemma fiberDensity_sinkPatch_measurable (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (B : Set (Fin 2 → ℝ))
    (hB : MeasurableSet B) (hBT : B ⊆ paramTriangle) :
    MeasurableSet (sinkPoint y j k '' B) := by
  have he : sinkPoint y j k '' B = sinkFace y i ∩
      (fun x => ![bary y x 0, bary y x j]) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨β,hβ,rfl⟩
      exact ⟨by rw [← sinkPoint_image_paramTriangle y hy i j k hi hj hk hij hik hjk]
                exact ⟨β,hBT hβ,rfl⟩,
        by simpa only [Set.mem_preimage, fiberDensity_sink_parameters y hy i j k hi hj hk hij hik hjk] using hβ⟩
    · rintro ⟨hx,hβ⟩
      exact ⟨![bary y x 0, bary y x j],hβ,fiberDensity_sink_inverse y hy i j k hi hj hk hij hik hjk x hx⟩
  rw [he]
  apply (fiberDensity_sinkFace_closed y i).measurableSet.inter
  apply hB.preimage
  apply measurable_pi_iff.mpr
  intro l
  fin_cases l <;> simpa using (fiberDensity_bary_continuous y _).measurable

end Laminar
