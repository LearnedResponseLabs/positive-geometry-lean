/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCorner
import Laminar.DualSlack
import Laminar.DualMeasure
import Laminar.FormsCramer
import Laminar.FormsBasic

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Subtract the first homogeneous row before expanding its determinant. -/
lemma dual_det_differences (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ) :
    (Matrix.of (fun i j : Fin k => y i.succ j - x j)).det =
      (homog (Function.update y 0 x)).det := by
  let H := homog (Function.update y 0 x)
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of fun i =>
    Fin.cases (Fin.cons 1 x)
      (fun r => Fin.cons 0 (fun j => y r.succ j - x j)) i
  let c : Fin (k+1) → ℝ := Fin.cons 0 (fun _ => -1)
  have he : M.det = H.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [M, H, c, homog, sub_eq_add_neg]
  rw [← he, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [M, Matrix.submatrix]

/-- The determinant of the weighted slack map includes every barycentric coordinate. -/
lemma dual_slack_det_abs (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    |(dualSlackMatrix y x).det| = |(homog y).det| * ∏ i, bary y x i := by
  have hμ (i) : 0 < bary y x i := hx i
  have h0 : (homog (Function.update y 0 x)).det = bary y x 0 * (homog y).det := by
    exact (div_mul_cancel₀ _ hD).symm
  rw [dualSlackMatrix, Matrix.det_mul, Matrix.det_diagonal, dual_det_differences,
    abs_mul, Finset.abs_prod, h0, abs_mul, abs_of_pos (hμ 0)]
  simp_rw [abs_neg, abs_of_pos (hμ _)]
  rw [Fin.prod_univ_succ]
  ring

/-- **The dual volume of a simplex** at positive barycentric coordinates, in every dimension. -/
theorem dualVolume_simplex (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    dualVolume (convexHull ℝ (Set.range y)) x = simplexForm y x := by
  have hμ (i) : 0 < bary y x i := hx i
  have hdet := dual_slack_det_abs y x hD hx
  have hA : (dualSlackMatrix y x).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hdet]
    exact ne_of_gt (mul_pos (abs_pos.mpr hD) (Finset.prod_pos fun i _ => hμ i))
  have hvol : volume (polarAt (convexHull ℝ (Set.range y)) x) =
      ENNReal.ofReal |(dualSlackMatrix y x).det|⁻¹ * ENNReal.ofReal (1 / k.factorial) := by
    rw [dual_polar_eq_slack_preimage y x hD hx,
      dual_volume_affine_preimage _ _ hA, volume_cornerSimplex]
  rw [dualVolume, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    simplexForm_eq_bary, hdet]
  change (k.factorial : ℝ) * ((|(homog y).det| * ∏ i, bary y x i)⁻¹ * (1 / k.factorial)) =
    1 / (|(homog y).det| * ∏ i, bary y x i)
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- Plane specialization of the dual volume identity. -/
theorem dualVolume_simplex_two (y : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    2 * (volume (polarAt (convexHull ℝ (Set.range y)) x)).toReal = simplexForm y x := by
  simpa [dualVolume, Nat.factorial] using dualVolume_simplex y x hD hx

/-- Space specialization with the accepted determinant expression. -/
theorem dualVolume_simplex_three (y : Fin 4 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    6 * (volume (polarAt (convexHull ℝ (Set.range y)) x)).toReal =
      |(homog y).det| ^ 3 / ∏ i, (homog (Function.update y i x)).det := by
  have h := dualVolume_simplex y x hD hx
  rw [simplexForm_three] at h
  norm_num [dualVolume, Nat.factorial] at h ⊢
  exact h

end Laminar
