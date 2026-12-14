/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityDefs
import Laminar.FisherSectionBridge
import Laminar.FisherArea

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

theorem seedBary_eq_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (μ : Fin 2 → ℝ) :
    bary y (sectionPoint y 0 μ) = seedBary μ := by
  simpa [seedBary] using fisher_section_bary y hy 0 μ

lemma fiberDensity_triArea_pos (p q r u : Fin 3 → ℝ)
    (h : u ⬝ᵥ crossProduct (q-p) (r-p) ≠ 0) : 0 < triArea p q r := by
  rw [fisher_triArea_norm]
  apply div_pos (norm_pos_iff.mpr ?_) (by norm_num)
  intro he
  have hc : crossProduct (q-p) (r-p) = 0 := by
    simpa using congrArg WithLp.ofLp he
  exact h (by rw [hc]; simp)

lemma fiberDensity_faceArea_pos (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (i : Fin 4) : 0 < faceArea y i := by
  have ht : (y i - y (i.succAbove 0)) ⬝ᵥ
      crossProduct (y (i.succAbove 1) - y (i.succAbove 0))
        (y (i.succAbove 2) - y (i.succAbove 0)) =
      (if i = 0 ∨ i = 2 then -1 else 1) * (homog y).det := by
    fin_cases i
    · change (y 0-y 1) ⬝ᵥ crossProduct (y 2-y 1) (y 3-y 1) = -1 * (homog y).det
      rw [← fisher_triple_det y]
      simp [dotProduct, crossProduct, Fin.sum_univ_succ]
      ring
    · change (y 1-y 0) ⬝ᵥ crossProduct (y 2-y 0) (y 3-y 0) = 1 * (homog y).det
      rw [one_mul, fisher_triple_det]
    · change (y 2-y 0) ⬝ᵥ crossProduct (y 1-y 0) (y 3-y 0) = -1 * (homog y).det
      rw [← fisher_triple_det y]
      simp [dotProduct, crossProduct, Fin.sum_univ_succ]
      ring
    · change (y 3-y 0) ⬝ᵥ crossProduct (y 1-y 0) (y 2-y 0) = 1 * (homog y).det
      rw [← fisher_triple_det y]
      simp [dotProduct, crossProduct, Fin.sum_univ_succ]
      ring
  apply fiberDensity_triArea_pos _ _ _ (y i-y (i.succAbove 0))
  rw [ht]
  split_ifs <;> simpa using hy

theorem fiberDensity_area_weights (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (i : Fin 4)
    (hi : i ≠ 0) (b : ℝ) :
    fiberDensity y (faceArea y) ρ i b =
      ρ * (faceArea y 0 / (faceArea y 0 - (∑ j, orientW (faceArea y) j) * b)) ^ 3 := by
  have h0 := ne_of_gt (fiberDensity_faceArea_pos y hy 0)
  have hi' := ne_of_gt (fiberDensity_faceArea_pos y hy i)
  have hc : faceArea y 0 / faceArea y i * (faceArea y i / faceArea y 0) = 1 := by
    field_simp
  unfold fiberDensity
  calc
    _ = (ρ * (faceArea y 0 / faceArea y i * (faceArea y i / faceArea y 0))) *
        (faceArea y 0 / (faceArea y 0 - (∑ j, orientW (faceArea y) j) * b)) ^ 3 := by ring
    _ = _ := by rw [hc, mul_one]

lemma fiberDensity_corner_areas (i : Fin 4) :
    faceArea FisherFixtures.cornerTet i = if i = 0 then Real.sqrt 3 / 2 else 1 / 2 := by
  fin_cases i <;> norm_num [faceArea, triArea, FisherFixtures.cornerTet,
    Fin.sum_univ_succ, crossProduct, Fin.succAbove, Fin.reduceFinMk, Fin.lt_def,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

theorem fiberDensity_cornerTet :
    fiberDensity FisherFixtures.cornerTet (faceArea FisherFixtures.cornerTet) 1 1 0 = 1 ∧
      fiberDensity FisherFixtures.cornerTet (faceArea FisherFixtures.cornerTet) 1 1 1 = Real.sqrt 3 / 9 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : faceArea FisherFixtures.cornerTet 0 = Real.sqrt 3 / 2 := by
    simpa using fiberDensity_corner_areas 0
  have hi (i : Fin 4) (hi : i ≠ 0) : faceArea FisherFixtures.cornerTet i = 1 / 2 := by
    simpa [hi] using fiberDensity_corner_areas i
  have hS : ∑ j, orientW (faceArea FisherFixtures.cornerTet) j = Real.sqrt 3 / 2 - 3 / 2 := by
    simp [orientW, Fin.sum_univ_succ, h0, hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]
    ring
  rw [fiberDensity, fiberDensity, hS, h0, hi 1 (by decide)]
  norm_num
  field_simp
  nlinarith

end Laminar
