/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualDefs

noncomputable section
open MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Affine changes of coordinates with nonsingular linear part rescale Lebesgue volume. -/
lemma dual_volume_affine_preimage (A : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ)
    (hA : A.det ≠ 0) (S : Set (Fin k → ℝ)) :
    volume ((fun z => b + A.mulVec z) ⁻¹' S) = ENNReal.ofReal |A.det|⁻¹ * volume S := by
  change volume (Matrix.toLin' A ⁻¹' ((fun w => b + w) ⁻¹' S)) = _
  rw [Measure.addHaar_preimage_linearMap volume (by simpa using hA)]
  rw [measure_preimage_add]
  simp only [LinearMap.det_toLin', abs_inv]

end Laminar
