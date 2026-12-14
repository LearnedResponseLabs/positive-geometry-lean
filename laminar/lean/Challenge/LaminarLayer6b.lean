/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskDefs

/-! # Laminar, layer 6 (batch 2a): the frozen statements (to be frozen in `Challenge/LaminarLayer6b.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-! ## The combinatorics of the disk (`prop:disks`(b), LTC-18) -/

/-- A stacked fill of `n` labels has `n − 3` tiles. -/
theorem tetStack_card {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) : K.card = n - 3 := by
  sorry

/-- The tiles with their shared faces form a tree (the split tree without its leaves). -/
theorem tileGraph_isTree {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) : (tileGraph K).IsTree := by
  sorry

/-- Every edge of a tile lies in a hull facet (`sec:sections`: "every edge of a tile is an edge of the hull"). -/
theorem tile_edge_boundary {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {T : Finset (Fin n)}
    (hT : T ∈ K) {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ F ∈ boundaryFaces K, a ∈ F ∧ b ∈ F := by
  sorry

/-- Every hull facet contains exactly two edges of mixed colour (it has both colours, two and one). -/
theorem boundaryFace_mixed_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) {F : Finset (Fin n)} (hF : F ∈ boundaryFaces K) :
    {e | e ∈ mixedEdges K c ∧ e ⊆ F}.ncard = 2 := by
  sorry

/-- **The boundary of the disk is a `(2n − 4)`-gon** whose corners are the edges of mixed colour and whose sides are
the hull facets: the edges of mixed colour can be listed cyclically so that consecutive ones span a hull facet, and
every hull facet is spanned by exactly one consecutive pair. -/
theorem boundary_cycle {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) :
    ∃ e : Fin (2 * n - 4) → Finset (Fin n), Function.Injective e ∧ (∀ i, e i ∈ mixedEdges K c) ∧
      (∀ x ∈ mixedEdges K c, ∃ i, e i = x) ∧ (∀ i, e i ∪ e (finRotate _ i) ∈ boundaryFaces K) ∧
      ∀ F ∈ boundaryFaces K, ∃! i, e i ∪ e (finRotate _ i) = F := by
  sorry

/-! ## The embedded quadrilaterals (`prop:disks`(b)) -/

/-- **One quadrilateral in each tile.** In a tile of four points in general position with two labels of each colour,
the level set at `1/2` is the convex hull of the midpoints of its four edges of mixed colour, each a corner. -/
theorem tileLevel_eq_convexHull (X : Config n 3) (hgp : GeneralPosition X) {c : Fin n → Bool}
    {T : Finset (Fin n)} (hT : T.card = 4) (hb : (T.filter fun a => c a = true).card = 2) :
    tileLevel X T c = convexHull ℝ (mixedMidpoints X T c) ∧ (mixedMidpoints X T c).ncard = 4 ∧
      mixedMidpoints X T c ⊆ (tileLevel X T c).extremePoints ℝ := by
  sorry

/-- **Glued along shared faces.** For any two tiles of a stacked fill, their quadrilaterals meet exactly in the convex
hull of the midpoints of the edges of mixed colour among their common labels: the segment on a shared face, one
corner on a shared mixed edge, and nothing otherwise. -/
theorem tileLevel_inter (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) {T T' : Finset (Fin n)}
    (hT : T ∈ K) (hT' : T' ∈ K) :
    tileLevel X T c ∩ tileLevel X T' c = convexHull ℝ (mixedMidpoints X (T ∩ T') c) := by
  sorry

/-! ## The section in boundary order (`prop:sections`, LTC-19) -/

/-- **The corners of a planar section in the boundary order of the disk are in strictly convex position in that
order.** If a plane strictly separates a balanced colouring, list the edges of mixed colour cyclically so that
consecutive ones span a hull facet, and let `q i` be the crossing on the `i`-th edge. Then for every point `P` off the
plane, all the determinants `[q_i q_j q_l P]` with `i < j < l` have one sign. -/
theorem section_boundary_minors (X : Config n 3) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c) {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ}
    (hs : StrictlySeparates X h c) (e : Fin (2 * n - 4) → Finset (Fin n)) (he : Function.Injective e)
    (hm : ∀ i, e i ∈ mixedEdges K c) (hf : ∀ i, e i ∪ e (finRotate _ i) ∈ boundaryFaces K)
    (q : Fin (2 * n - 4) → Fin 3 → ℝ) (hq : ∀ i, ∃ a ∈ e i, ∃ b ∈ e i, a ≠ b ∧ q i = crossPt h (X a) (X b))
    (P : Fin 3 → ℝ) (hP : h P ≠ 0) (i j l i' j' l' : Fin (2 * n - 4)) (hij : i < j) (hjl : j < l)
    (hij' : i' < j') (hjl' : j' < l') :
    0 < (homog ![q i, q j, q l, P]).det * (homog ![q i', q j', q l', P]).det := by
  sorry

/-- **The section of a separable colouring is a topological disk.** -/
theorem planeSection_homeomorph_closedBall (X : Config n 3) (hgp : GeneralPosition X)
    {K : Finset (Finset (Fin n))} (hK : Stacking X Finset.univ K) {c : Fin n → Bool} (hb : Balanced K c)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h c) :
    Nonempty (planeSection X Finset.univ h ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  sorry

end Laminar
