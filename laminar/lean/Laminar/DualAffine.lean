/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualBasic
import Laminar.DualMeasure

noncomputable section
open scoped Matrix
open MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Affine coordinate changes preserve the base-point pairing through the transpose. -/
lemma dual_affine_pair (A : Matrix (Fin k) (Fin k) ℝ) (b z p x : Fin k → ℝ) :
    (∑ i,z i*((b+A.mulVec p) i-(b+A.mulVec x) i))=
      ∑ i,(A.transpose.mulVec z) i*(p i-x i) := by
  change z ⬝ᵥ ((b+A.mulVec p)-(b+A.mulVec x))=(A.transpose.mulVec z) ⬝ᵥ (p-x)
  have he : (b+A.mulVec p)-(b+A.mulVec x)=A.mulVec (p-x) := by rw [Matrix.mulVec_sub];abel
  rw [he]
  exact (Matrix.dotProduct_transpose_mulVec A (p-x) z).symm.trans (dotProduct_comm _ _)

/-- The polar transforms contragrediently; the translation cancels against the base point. -/
lemma dual_polar_affine (S : Set (Fin k → ℝ)) (x : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) :
    polarAt ((fun p => b+A.mulVec p) '' S) (b+A.mulVec x)=
      (fun z => (0 : Fin k → ℝ)+A.transpose.mulVec z) ⁻¹' polarAt S x := by
  simp only [zero_add]
  ext z
  constructor
  · intro hz p hp
    have h := hz (b+A.mulVec p) ⟨p,hp,rfl⟩
    rw [dual_affine_pair] at h
    exact h
  · rintro hz q ⟨p,hp,rfl⟩
    rw [dual_affine_pair]
    exact hz p hp

/-- An independent density check: the frozen dual volume has the affine Jacobian law. -/
lemma dualVolume_affine_covariance (S : Set (Fin k → ℝ)) (x : Fin k → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (hA : A.det ≠ 0) :
    dualVolume ((fun p => b+A.mulVec p) '' S) (b+A.mulVec x)=|A.det|⁻¹*dualVolume S x := by
  unfold dualVolume
  rw [dual_polar_affine,dual_volume_affine_preimage A.transpose 0 (by simpa using hA),ENNReal.toReal_mul]
  simp only [Matrix.det_transpose]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg A.det))]
  ring

end Laminar
