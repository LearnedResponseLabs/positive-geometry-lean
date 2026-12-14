/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualSimplex

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Absolute determinant formula without a sign restriction on the barycentric coordinates. -/
lemma dual_slack_det_abs_general (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) :
    |(dualSlackMatrix y x).det| = |(homog y).det| * ∏ i, |bary y x i| := by
  have h0 : (homog (Function.update y 0 x)).det = bary y x 0 * (homog y).det := by
    exact (div_mul_cancel₀ _ hD).symm
  rw [dualSlackMatrix, Matrix.det_mul, Matrix.det_diagonal, dual_det_differences,
    abs_mul, Finset.abs_prod, h0, abs_mul]
  simp_rw [abs_neg]
  rw [Fin.prod_univ_succ]
  ring

/-- The bounded weighted-slack simplex has the absolute canonical function as volume. -/
lemma dual_signed_slack_volume (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (hx : ∀ i, bary y x i ≠ 0) :
    (k.factorial : ℝ) * (volume ((fun z => (fun i : Fin k => bary y x i.succ) +
      (dualSlackMatrix y x).mulVec z) ⁻¹' cornerSimplex k)).toReal = |simplexForm y x| := by
  have hdet := dual_slack_det_abs_general y x hD
  have hA : (dualSlackMatrix y x).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hdet]
    exact mul_ne_zero (abs_ne_zero.mpr hD) (Finset.prod_ne_zero_iff.mpr fun i _ => abs_ne_zero.mpr (hx i))
  rw [dual_volume_affine_preimage _ _ hA, volume_cornerSimplex, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hdet,
    simplexForm_eq_bary, abs_div, abs_one, abs_mul, abs_abs, Finset.abs_prod]
  change (k.factorial : ℝ) * ((|(homog y).det| * ∏ i, |bary y x i|)⁻¹ * (1 / k.factorial)) =
    1 / (|(homog y).det| * ∏ i, |bary y x i|)
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

end Laminar
