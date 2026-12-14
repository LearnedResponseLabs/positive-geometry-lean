/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityDefs

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

/-! ## The seeds and the exit map -/

/-- The seed with parameter `μ` is the point `sectionPoint y 0 μ` of the source face. -/
theorem seedBary_eq_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (μ : Fin 2 → ℝ) :
    bary y (sectionPoint y 0 μ) = seedBary μ := by
  sorry

/-- **`prop:exit` from the source face:** from a seed inside `F_0` the forward flow is inside the tetrahedron for
`0 < t < T`, and at `T` it reaches exactly the sink faces minimising `λ_i / w_i`. -/
theorem seed_exit (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (μ : Fin 2 → ℝ) (h0 : 0 < μ 0) (h1 : 0 < μ 1)
    (h2 : μ 0 + μ 1 < 1) :
    0 < exitTime w (seedBary μ) ∧
      (∀ t, 0 < t → t < exitTime w (seedBary μ) → ∀ i, 0 < fisherFlow (orientW w) (seedBary μ) t i) ∧
      ∀ i, (fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) i = 0 ↔
        i ≠ 0 ∧ ∀ j, j ≠ 0 → seedBary μ i / w i ≤ seedBary μ j / w j) := by
  sorry

/-- A fiber ends on `F_i` exactly when its seed is in the closed catchment of `F_i`, boundary seeds included. -/
theorem exitPoint_mem_sinkFace_iff (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) (i : Fin 4) (hi : i ≠ 0) :
    exitPoint y w μ ∈ sinkFace y i ↔ sectionPoint y 0 μ ∈ catchment y w i := by
  sorry

/-! ## `cor:shares`, the average density -/

/-- The fibers' mass on `F_i` is the seeds' mass `ρ area(F_0)` times the share `w_i / W`. -/
theorem fiberMeasure_sinkFace (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : Fin 4) (hi : i ≠ 0) :
    fiberMeasure y w ρ (sinkFace y i) = ENNReal.ofReal (ρ * faceArea y 0 * (w i / sinkWeight w)) := by
  sorry

/-- The average density on `F_i` for any positive weights. -/
theorem avgFiberDensity_eq (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y w ρ i = ρ * (faceArea y 0 / faceArea y i) * (w i / sinkWeight w) := by
  sorry

/-- **`cor:shares`, area weights:** the average density is the same on the three sink faces,
`area(F_0) / W` times the seed density. -/
theorem avgFiberDensity_area_weights (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y (faceArea y) ρ i = faceArea y 0 / sinkWeight (faceArea y) * ρ := by
  sorry

/-- **`cor:shares`, area weights:** that average is less than the seed density. -/
theorem avgFiberDensity_lt_seed (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (hρ : 0 < ρ)
    (i : Fin 4) (hi : i ≠ 0) :
    avgFiberDensity y (faceArea y) ρ i < ρ := by
  sorry

/-! ## The density itself, which is why the paper says "average" -/

/-- The parameter triangle of `F_i = v_0 v_j v_k` covers exactly the closed face. -/
theorem sinkPoint_image_paramTriangle (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (i j k : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sinkPoint y j k '' paramTriangle = sinkFace y i := by
  sorry

/-- **The pushforward density:** on any measurable patch of `F_i` the fibers' mass is the integral of `fiberDensity`
against the face's area, `2 area(F_i)` times Lebesgue measure on its parameter triangle. -/
theorem fiberMeasure_sinkPatch (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ)
    (hw : ∀ i, 0 < w i) (ρ : ℝ) (hρ : 0 ≤ ρ) (i j k : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (B : Set (Fin 2 → ℝ)) (hB : MeasurableSet B)
    (hBT : B ⊆ paramTriangle) :
    fiberMeasure y w ρ (sinkPoint y j k '' B) =
      ∫⁻ β in B, ENNReal.ofReal (fiberDensity y w ρ i (β 0) * (2 * faceArea y i)) := by
  sorry

/-- With area weights the density is `ρ (area(F_0) / (area(F_0) - S b))^3`. -/
theorem fiberDensity_area_weights (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (ρ : ℝ) (i : Fin 4)
    (hi : i ≠ 0) (b : ℝ) :
    fiberDensity y (faceArea y) ρ i b =
      ρ * (faceArea y 0 / (faceArea y 0 - (∑ j, orientW (faceArea y) j) * b)) ^ 3 := by
  sorry

/-- Along a fiber, the varying factor of the density at its end is `exp(3 S T)`, with `T` the exit time. -/
theorem fiberDensity_exit_time (y : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (ρ : ℝ) (i : Fin 4)
    (μ : Fin 2 → ℝ) (h0 : 0 < μ 0) (h1 : 0 < μ 1) (h2 : μ 0 + μ 1 < 1) :
    fiberDensity y w ρ i (fisherFlow (orientW w) (seedBary μ) (exitTime w (seedBary μ)) 0) =
      ρ * (faceArea y 0 / faceArea y i) * (w i / w 0) *
        Real.exp (3 * (∑ j, orientW w j) * exitTime w (seedBary μ)) := by
  sorry

/-- On `0, e_1, e_2, e_3` with area weights the density is not constant: at unit seed density it is `1` where `F_1` meets
the source face and `√3 / 9` at the apex. -/
theorem fiberDensity_cornerTet :
    fiberDensity FisherFixtures.cornerTet (faceArea FisherFixtures.cornerTet) 1 1 0 = 1 ∧
      fiberDensity FisherFixtures.cornerTet (faceArea FisherFixtures.cornerTet) 1 1 1 = Real.sqrt 3 / 9 := by
  sorry

end Laminar
