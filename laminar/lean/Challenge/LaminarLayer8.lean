/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipDefs

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}


/-- **A cell of `k + 2` points** (LTC-27): its laminar tilings number `C(p, 2) + C(q, 2)`, the sides of its affine
dependence having `p` and `q` labels, and any two are related by a flip. -/
theorem cell_tilings {k : ℕ} (X : Config (k + 2) k) (hk : 1 ≤ k) (hgp : GeneralPosition X) :
    {T : Finset (Finset (Fin (k + 2))) | ∃ Sp, Tiling X Finset.univ ∅ T Sp}.ncard =
        (posSide X).card.choose 2 + (negSide X).card.choose 2 ∧
      ∀ T T' : Finset (Finset (Fin (k + 2))), (∃ Sp, Tiling X Finset.univ ∅ T Sp) →
        (∃ Sp, Tiling X Finset.univ ∅ T' Sp) → T ≠ T' → FlipAdj X T T' := by
  sorry

/-- **The local flip bound** (from LTC-27): an interior face of a laminar tiling has fewer flips than its merged cell
has laminar splittings, `C(p, 2) + C(q, 2)`. -/
theorem flipPairs_le {k : ℕ} (X : Config n k) (hgp : GeneralPosition X) {T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)} (hf : InteriorFace k T t₁ t₂)
    (hC : (t₁ ∪ t₂).card = k + 2) :
    (flipPairs X T t₁ t₂).Finite ∧
      (flipPairs X T t₁ t₂).ncard + 1 ≤
        (posSide (cellConfig X (t₁ ∪ t₂) hC)).card.choose 2 +
          (negSide (cellConfig X (t₁ ∪ t₂) hC)).card.choose 2 := by
  sorry

/-- **Convex planar configurations** (LTC-28): the laminar tilings are the triangulations. -/
theorem planar_tiling_iff (X : Config n 2) (hn : 3 ≤ n) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    (T : Finset (Finset (Fin n))) :
    (∃ Sp, Tiling X Finset.univ ∅ T Sp) ↔ IsTriangulation X T := by
  sorry

/-- **One flip per interior edge** (LTC-28): in convex position every interior edge of a laminar tiling has exactly one
flip, the other diagonal of its quadrilateral. -/
theorem planar_flipPairs (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)}
    (hf : InteriorFace 2 T t₁ t₂) :
    flipPairs X T t₁ t₂ = {t₁ ∩ t₂} := by
  sorry

/-- **The flip graph is `(n - 3)`-regular** (LTC-28, a property of the associahedron's graph). -/
theorem planar_flip_degree (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) :
    {T' | FlipAdj X T T'}.ncard = n - 3 := by
  sorry

/-- **The flip graph is connected** (LTC-28, a property of the associahedron's graph). -/
theorem planar_flip_connected (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {T T' Sp Sp' : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp)
    (ht' : Tiling X Finset.univ ∅ T' Sp') :
    Relation.ReflTransGen (FlipAdj X) T T' := by
  sorry

/-- **The exchange relation** (LTC-28): `Δ(z,i,k) Δ(z,j,l) = Δ(z,i,j) Δ(z,k,l) + Δ(z,i,l) Δ(z,j,k)`, here with
`a, b, c, d` for `i, j, k, l`. Across a flip of the quadrilateral `a b c d`, `ac` and `bd` are the exchanged
diagonals. -/
theorem delta_exchange (X : Config n 2) (z : Fin 2 → ℝ) (a b c d : Fin n) :
    delta X z a c * delta X z b d = delta X z a b * delta X z c d + delta X z a d * delta X z b c := by
  sorry

/-- **The positive region** (LTC-28): for a polygon labelled counter-clockwise, every `Δ(z, i, j)` with `i < j` is
positive exactly when `z` lies beyond the edge `{0, n - 1}` and beneath every other edge. -/
theorem delta_pos_iff {m : ℕ} (X : Config (m + 3) 2)
    (hpos : ∀ a b c : Fin (m + 3), a < b → b < c → 0 < orient X ![a, b, c]) (z : Fin 2 → ℝ) :
    (∀ a b : Fin (m + 3), a < b → 0 < delta X z a b) ↔ BeyondLastEdge X z := by
  sorry

/-- **Off convex position** (LTC-28): if the quadrilateral of an interior edge is not convex, its interior point is
an endpoint of the edge, the other diagonal is no split, and every flip re-splits through the interior point and
leaves a pocket. -/
theorem nonconvex_face (X : Config n 2) (hgp : GeneralPosition X) {T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X Finset.univ ∅ T Sp) {t₁ t₂ : Finset (Fin n)} (hf : InteriorFace 2 T t₁ t₂) {w : Fin n}
    (hw : w ∈ t₁ ∪ t₂) (hin : X w ∈ convexHull ℝ (X '' (((t₁ ∪ t₂).erase w : Finset (Fin n)) : Set (Fin n)))) :
    w ∈ t₁ ∩ t₂ ∧ (∀ x y : Fin n, x ≠ y → t₁ ∩ t₂ = {x, y} → ¬ PairSplits X (t₁ ∪ t₂) x y) ∧
      ∀ p ∈ flipPairs X T t₁ t₂, w ∉ p ∧ ∀ x y : Fin n, p = {x, y} → ¬ PairCovers X (t₁ ∪ t₂) x y := by
  sorry

/-- **A five-point cell in convex position** (LTC-29): its dependence has sides of two and three labels, so it has one
filling splitting and three pocketed ones. -/
theorem fiveCell_sides (X : Config 5 3) (hgp : GeneralPosition X) (hcp : ConvexPosition X) :
    ((posSide X).card = 2 ∧ (negSide X).card = 3) ∨ ((posSide X).card = 3 ∧ (negSide X).card = 2) := by
  sorry

/-- **The three-term relation through the common point** (LTC-29): with `g` the common point of the equatorial split
facet `{g, f₁, f₂}` and an axial one `{g, a, b}`, `[g f₁ f₂][g a b] = [g a f₁][g b f₂] - [g a f₂][g b f₁]`. -/
theorem delta3_exchange (X : Config n 3) (z : Fin 3 → ℝ) (g a b f₁ f₂ : Fin n) :
    delta3 X z g f₁ f₂ * delta3 X z g a b =
      delta3 X z g a f₁ * delta3 X z g b f₂ - delta3 X z g a f₂ * delta3 X z g b f₁ := by
  sorry

/-- **The lift of the moment curve** (LTC-29): the upper hull of the lift `t ↦ t⁴` has the cells
`{0, j + 1, j + 2, n - 1}` (layer 3's `positiveTiles`). -/
theorem moment_upperLift_eq {m : ℕ} (t : Fin (m + 4) → ℝ) (ht : StrictMono t) :
    upperLiftCells (momentCurve t) (fun i => t i ^ 4) = positiveTiles m := by
  sorry

/-- **The moment curve's fill** (LTC-29): the laminar fill is the triangulation of the cyclic polytope induced by the
lift `t ↦ t⁴` (its upper hull), and it is the only laminar tiling that is a triangulation. -/
theorem moment_fill {m : ℕ} (t : Fin (m + 4) → ℝ) (ht : StrictMono t) :
    (∃ Sp, Tiling (momentCurve t) Finset.univ ∅ (upperLiftCells (momentCurve t) fun i => t i ^ 4) Sp ∧
        IsTriangulation (momentCurve t) (upperLiftCells (momentCurve t) fun i => t i ^ 4)) ∧
      ∀ T Sp : Finset (Finset (Fin (m + 4))), Tiling (momentCurve t) Finset.univ ∅ T Sp →
        IsTriangulation (momentCurve t) T → T = upperLiftCells (momentCurve t) fun i => t i ^ 4 := by
  sorry

end Laminar
