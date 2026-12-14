/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBallDefs

/-! # Laminar, layer 6 (batch 3): the frozen statements -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- **The glued quadrilaterals form a topological disk** (`prop:disks`(b), LTC-18), for every balanced colouring. -/
theorem levelDisk_homeomorph_closedBall (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) :
    Nonempty (levelDisk X K c ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  sorry

/-- **Its boundary circle is its part on the hull facets** (`prop:disks`(b): "its boundary crosses every hull facet
once"): some homeomorphism onto the closed unit disk takes exactly the points on the hull-facet segments to the unit
circle. -/
theorem levelDisk_homeomorph_closedBall_rim (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) :
    ∃ φ : levelDisk X K c ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ x : levelDisk X K c,
        ((φ x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
          (x : Fin 3 → ℝ) ∈ diskRim X K c) := by
  sorry

end Laminar
