/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualSimplex

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar.DualFixtures
open Laminar
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

/-- Explicit plane determinant, retaining the row convention. -/
lemma dual_homog_plane_det (y : Fin 3 → Fin 2 → ℝ) :
    (homog y).det = (y 1 0 - y 0 0) * (y 2 1 - y 0 1) -
      (y 1 1 - y 0 1) * (y 2 0 - y 0 0) := by
  have he : homog y = !![1, y 0 0, y 0 1; 1, y 1 0, y 1 1; 1, y 2 0, y 2 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, Matrix.det_fin_three]
  simp
  ring

lemma dual_stdTriangle_det : (homog stdTriangle).det = 1 := by
  norm_num [dual_homog_plane_det, stdTriangle]

lemma dual_stdTriangle_centroid_bary (i : Fin 3) :
    (homog (Function.update stdTriangle i ![1/3, 1/3])).det / (homog stdTriangle).det = 1/3 := by
  fin_cases i <;> norm_num [dual_homog_plane_det, stdTriangle, Function.update, Fin.ext_iff]

lemma dual_stdTriangle_centroid_function : simplexForm stdTriangle ![1/3,1/3] = 27 := by
  rw [simplexForm_eq_bary]
  simp_rw [dual_stdTriangle_centroid_bary]
  rw [dual_stdTriangle_det]
  norm_num [Fin.prod_univ_succ]

theorem stdTriangle_centroid : dualVolume (convexHull ℝ (Set.range stdTriangle)) ![1/3, 1/3] = 27 := by
  rw [dualVolume_simplex stdTriangle _ (by rw [dual_stdTriangle_det]; norm_num)
    (fun i => by rw [dual_stdTriangle_centroid_bary]; norm_num), dual_stdTriangle_centroid_function]

end Laminar.DualFixtures
