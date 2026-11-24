/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Projection
import CyclicPoint.Layer8b.WedgeEval
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N m : ℕ}

theorem wedge_powerForm_perp (η : Fin N → ℝ) (hη : η ≠ 0) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) :
    wedgeOne η (powerForm A m) =
      wedgeOne η (powerForm (perpProj ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η) * A *
        perpProj ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η)) m) := by
  let s := Real.sqrt (η ⬝ᵥ η)
  let u := s⁻¹ • η
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (dot_self_pos η hη)).ne'
  have he : s • u=η := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  change wedgeOne η (powerForm A m) = wedgeOne η (powerForm (perpProj u*A*perpProj u) m)
  apply formEval_ext
  intro Z
  by_cases hz : FullRowRank Z
  · obtain ⟨Q,R,hQ,hR,rfl,hp⟩ := adapt_rows Z hz u
    rw [formEval_rowChange,formEval_rowChange]
    congr 1
    rw [← he,wedgeOne_smul s u (powerForm A m),
      wedgeOne_smul s u (powerForm (perpProj u*A*perpProj u) m),
      formEval_smul,formEval_smul]
    congr 1
    rw [wedge_eval_adapted u _ _ hp,wedge_eval_adapted u _ _ hp]
    congr 1
    exact (powerForm_eval_perp u A hA _ (funext hp)).symm
  · rw [formEval_eq_zero_of_not_fullRank _ Z hz,formEval_eq_zero_of_not_fullRank _ Z hz]

end CyclicPoint.Layer8b
