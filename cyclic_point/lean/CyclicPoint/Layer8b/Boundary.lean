/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Reduction
import CyclicPoint.Layer8b.Restriction
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d k : ℕ}

/-- Participation on the image subspace is the squared evaluation of its restricted all-ones form. -/
lemma part_image_mul_gram (S : Matrix (Fin N) (Fin d) ℝ) (hS : S.transpose*S=1)
    (Y : Matrix (Fin k) (Fin d) ℝ) :
    part (Y*S.transpose)*(Y*Y.transpose).det = (formEval (pullback (allOnes N k) S) Y)^2 := by
  rw [pullback_eval,← part_mul_gram,image_gram S hS]

/-- The boundary paper's restricted participation bound, for every image plane. -/
lemma part_image_le_sq_comass (S : Matrix (Fin N) (Fin d) ℝ) (hS : S.transpose*S=1)
    (c : ℝ) (hc : IsComass (pullback (allOnes N k) S) c) (Y : Matrix (Fin k) (Fin d) ℝ) :
    part (Y*S.transpose) ≤ c^2 := by
  rw [part_eq_eval_div,image_gram S hS,← pullback_eval]
  by_cases h : (Y*Y.transpose).det=0
  · rw [h,div_zero]
    exact sq_nonneg _
  · exact (div_le_iff₀ (lt_of_le_of_ne (gram_nonneg Y) (Ne.symm h))).mpr (hc.2.1 Y)

/-- Equality in the restricted participation bound is precisely calibration of the restricted form. -/
lemma part_image_eq_sq_comass_iff (S : Matrix (Fin N) (Fin d) ℝ) (hS : S.transpose*S=1)
    (c : ℝ) (Y : Matrix (Fin k) (Fin d) ℝ) (hY : FullRowRank Y) :
    part (Y*S.transpose)=c^2 ↔ Attains (pullback (allOnes N k) S) c Y := by
  rw [part_eq_eval_div,image_gram S hS,← pullback_eval,div_eq_iff (Layer5.gram_pos Y hY).ne']
  exact ⟨fun h => ⟨hY,h⟩,fun h => h.2⟩

end CyclicPoint.Layer8b
