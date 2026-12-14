/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonGeometry

noncomputable section
open MeasureTheory
namespace Laminar

lemma dual_bary_pos_of_interior {k : ℕ} (y : Fin (k+1) → Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (x : Fin k → ℝ)
    (hx : x ∈ interior (convexHull ℝ (Set.range y))) (q : Fin (k+1)) : 0 < bary y x q := by
  have hn := (dual_bary_hull y hD x).mp (interior_subset hx) q
  by_contra hnot
  have hz : bary y x q=0 := le_antisymm (le_of_not_gt hnot) hn
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let t : ℝ := r/(2*(‖x-y q‖+1))
  have ht : 0 < t := div_pos hr (by positivity)
  let p := (1+t) • x + (-t) • y q
  have hpdist : dist p x < r := by
    have he : p-x=t • (x-y q) := by ext j; simp [p]; ring
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(‖x-y q‖+1))).mpr
    have hn : 0 ≤ ‖x-y q‖ := norm_nonneg _
    nlinarith
  have hpmem := interior_subset (hrball hpdist)
  have hpn := (dual_bary_hull y hD p).mp hpmem q
  have heval : bary y p q= -t := by
    rw [show p=(1+t) • x + (-t) • y q from rfl,dual_bary_mix y hD _ _ _ _ (by ring),
      hz,dual_bary_vertex y hD q q,if_pos rfl]
    ring
  rw [heval] at hpn
  linarith

end Laminar
