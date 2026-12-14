/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskOrderGeometry

noncomputable section
namespace Laminar
variable {n : ℕ}

theorem section_boundary_minors (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h c) (e : Fin (2 * n - 4) → Finset (Fin n)) (he : Function.Injective e)
    (hm : ∀ i, e i ∈ mixedEdges K c) (hf : ∀ i, e i ∪ e (finRotate _ i) ∈ boundaryFaces K)
    (q : Fin (2 * n - 4) → Fin 3 → ℝ) (hq : ∀ i, ∃ a ∈ e i, ∃ b ∈ e i, a ≠ b ∧ q i = crossPt h (X a) (X b))
    (P : Fin 3 → ℝ) (hP : h P ≠ 0) (i j l i' j' l' : Fin (2 * n - 4)) (hij : i < j) (hjl : j < l)
    (hij' : i' < j') (hjl' : j' < l') :
    0 < (homog ![q i, q j, q l, P]).det * (homog ![q i', q j', q l', P]).det := by
  have hinj := disk_crossing_injective X hgp hK hs e he hm q hq
  have hz : ∀ t, h (q t) = 0 := fun t =>
    (sectionCorners_extreme X hgp hK hb hs (disk_crossing_mem X hs (hm t) (hq t))).1.2
  have hside := disk_side_forms X hgp hK hb hs e he hm hf q hq
  have hlen : 3 ≤ 2*n-4 := by
    have hl := l.isLt
    have h1 : i.val < j.val := hij
    have h2 : j.val < l.val := hjl
    omega
  exact disk_ordered_plane_minors_any hlen q hinj h hz hside P hP i j l i' j' l' hij hjl hij' hjl'

end Laminar
