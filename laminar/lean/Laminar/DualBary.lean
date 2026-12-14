/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualSimplex

noncomputable section
open scoped Topology Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma dual_bary_continuous (y : Fin (k+1) → Fin k → ℝ) (i : Fin (k+1)) :
    Continuous (fun x => bary y x i) := by
  unfold bary homog
  fun_prop

/-- Strictly positive barycentric coordinates give an ambient interior point. -/
lemma dual_simplex_interior (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (hx : ∀ i, 0 < bary y x i) :
    x ∈ interior (convexHull ℝ (Set.range y)) := by
  let U : Set (Fin k → ℝ) := {z | ∀ i, 0 < bary y z i}
  have ho : IsOpen U := by
    dsimp [U]
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (dual_bary_continuous y i)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds hx)
  intro z hz
  exact mem_convexHull_of_exists_fintype (bary y z) y (fun i => (hz i).le)
    (forms_bary_sum y z hD) (fun i => Set.mem_range_self i) (forms_bary_point y z hD)

end Laminar
