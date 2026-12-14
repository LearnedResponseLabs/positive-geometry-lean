/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PosSecDefs

/-! # Laminar, layer 7: the frozen statements (to be frozen in `Challenge/LaminarLayer7.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-! ## Totally positive configurations (`prop:positivesections`, LTC-20) -/

/-- **Five points** (`prop:positivesections`): every balanced colouring of the positive fill is separable. -/
theorem positive_sections_five (X : Config 5 3) (hpos : AllPositive X) (c : Fin 5 → Bool)
    (hc : Balanced (positiveTiles 1) c) : Separable X c := by
  sorry

/-- **Six points** (`prop:positivesections`): two of the three balanced colourings are separable, so four labelled
colourings, each counted with its exchange. -/
theorem positive_sections_six (X : Config 6 3) (hpos : AllPositive X) :
    {c : Fin 6 → Bool | Balanced (positiveTiles 2) c ∧ Separable X c}.ncard = 4 := by
  sorry

/-- **Seven points or more** (`prop:positivesections`): a balanced colouring is separable iff it is the colouring of
the spine `x_1 x_n`. -/
theorem positive_sections_large {m : ℕ} (hm : 3 ≤ m) (X : Config (m + 4) 3) (hpos : AllPositive X)
    (c : Fin (m + 4) → Bool) (hc : Balanced (positiveTiles m) c) :
    Separable X c ↔ ∀ i, (c i = c 0 ↔ i = 0 ∨ i = Fin.last (m + 3)) := by
  sorry

/-- **The corners of the spine section, in order** (`prop:positivesections`, `fig:section`): for a plane strictly
separating the spine colouring, the crossings on `x_1x_2, …, x_1x_(n-1), x_(n-1)x_n, …, x_2x_n` are the corners of the
section, and they are in its boundary order: for every point `P` off the plane, all `[q_i q_j q_l P]` with
`i < j < l` have one sign (the convention of batch 2a's `section_boundary_minors`). -/
theorem positive_section_corners {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X)
    {h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hs : StrictlySeparates X h (spineCol m)) :
    Set.range (fun r : Fin (2 * m + 4) => posCorner X h r) = sectionCorners X (positiveTiles m) (spineCol m) h ∧
      ∀ P : Fin 3 → ℝ, h P ≠ 0 → ∀ i j l i' j' l' : ℕ, i < j → j < l → l < 2 * m + 4 → i' < j' → j' < l' →
        l' < 2 * m + 4 →
        0 < det4 (posCorner X h i) (posCorner X h j) (posCorner X h l) P *
          det4 (posCorner X h i') (posCorner X h j') (posCorner X h l') P := by
  sorry

/-! ## The zigzag (`rem:zigzag`, LTC-24, without the triangulation of `A_{2n-4,k,2}`) -/

/-- **The zigzag rule's orientation** (`rem:zigzag`): on the tile `{x_1, x_i, x_(i+1), x_n}` of a positive fill,
`det(x_n − x_1, x_i − x_1, x_(i+1) − x_1) > 0`. So the rule orders the tile's other two vertices as `x = x_i`,
`y = x_(i+1)`, and joins the corners on `x_1 x_(i+1)` and `x_i x_n`. -/
theorem zigzag_rule_pos {m : ℕ} (X : Config (m + 4) 3) (hpos : AllPositive X) (x y : Fin (m + 4))
    (hx : 0 < (x : ℕ)) (hxy : (y : ℕ) = x + 1) (hy : (y : ℕ) < m + 3) :
    0 < Matrix.det (Matrix.of ![X (Fin.last (m + 3)) - X 0, X x - X 0, X y - X 0]) := by
  sorry

/-- **The spine from the tiles** (`rem:zigzag`): for `n ≥ 6` the labels lying in every tile of the positive fill are
exactly the spine `x_1, x_n`. -/
theorem positive_tiles_inter {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 4)) :
    (∀ T ∈ positiveTiles m, x ∈ T) ↔ x = 0 ∨ x = Fin.last (m + 3) := by
  sorry

/-- **For `n = 5` the two tiles share a triangle** (`rem:zigzag`): `x_1 x_3 x_5`. -/
theorem positive_tiles_inter_five (x : Fin 5) :
    (∀ T ∈ positiveTiles 1, x ∈ T) ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  sorry

/-- **A positive bipyramid with a symmetry of order three** (`rem:zigzag`): five points all of whose ordered maximal
minors are positive, and an orientation-preserving affine map of order three of `ℝ³` that moves them as the cycle
`0 → 2 → 4 → 0`, fixing `1` and `3`. It preserves the tiles and permutes the three edges of the shared triangle. -/
theorem positive_bipyramid_symmetry :
    ∃ X : Config 5 3, AllPositive X ∧ ∃ (A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)) (σ : Equiv.Perm (Fin 5)),
      0 < LinearMap.det A.linear ∧ (∀ z, A (A (A z)) = z) ∧ (∀ i, X (σ i) = A (X i)) ∧
      relabelTiles σ (positiveTiles 1) = positiveTiles 1 ∧
      σ 0 = 2 ∧ σ 2 = 4 ∧ σ 4 = 0 ∧ σ 1 = 1 ∧ σ 3 = 3 := by
  sorry

/-- **No rule using only the tiles and the orientation of space chooses the spine for `n = 5`** (`rem:zigzag`). A rule
`ρ` that assigns a set of labels to each positive configuration of five points, is invariant under
orientation-preserving affine maps, and is equivariant under the relabellings that keep the tiles and positivity,
cannot always choose one of the three edges `x_1x_5`, `x_1x_3`, `x_3x_5` of the triangle the two tiles share. -/
theorem no_spine_rule_five :
    ¬ ∃ ρ : Config 5 3 → Finset (Fin 5),
      (∀ (X : Config 5 3) (A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ)), AllPositive X → 0 < LinearMap.det A.linear →
        ρ (fun i => A (X i)) = ρ X) ∧
      (∀ (X : Config 5 3) (σ : Equiv.Perm (Fin 5)), AllPositive X → AllPositive (fun i => X (σ i)) →
        relabelTiles σ (positiveTiles 1) = positiveTiles 1 →
        ρ (fun i => X (σ i)) = (ρ X).map σ.symm.toEmbedding) ∧
      ∀ X : Config 5 3, AllPositive X → ρ X ∈ ({{0, 4}, {0, 2}, {2, 4}} : Finset (Finset (Fin 5))) := by
  sorry

/-! ## The `m = 1` picture without its interfaces (`rem:mone`, LTC-35) -/

/-- The eleven-point fill is a stacked fill by tetrahedra. -/
theorem fill11_tetStack : TetStack Finset.univ fill11 := by
  sorry

/-- **No Hamiltonian cycle** (`rem:mone`(c)): in every realization of the eleven-point fill, the graph of the hull has
no Hamiltonian cycle. -/
theorem fill11_no_hamiltonian (X : Config 11 3) (hX : Realizes X fill11) (a : Fin 11)
    (p : (hullGraph X).Walk a a) : ¬ p.IsHamiltonianCycle := by
  sorry

/-- **Yet each balanced colouring is separable in some realization** (`rem:mone`(c)). -/
theorem fill11_separable (c : Fin 11 → Bool) (hc : Balanced fill11 c) :
    ∃ X : Config 11 3, Realizes X fill11 ∧ Separable X c := by
  sorry

/-- **The Plücker coordinates of the plane through `p`** (`rem:mone`(a)): for three affine functions vanishing at
`p`, the minor of their values at the points `i, j, k` is the determinant of their linear parts times
`[p x_i x_j x_k]`. -/
theorem throughPlane_plucker (X : Config n 3) (p : Fin 3 → ℝ) (f : Fin 3 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    (hf : ∀ r, f r p = 0) (i j k : Fin n) :
    Matrix.det (Matrix.of fun r s => f r (X (![i, j, k] s))) =
      Matrix.det (Matrix.of fun r s => (f r).linear (Pi.single s 1)) * det4 p (X i) (X j) (X k) := by
  sorry

/-- **A totally positive 3-plane** (`rem:mone`(a)): if all maximal minors of `[1; x]` are positive and
`[p x_i x_j x_k] > 0` for `i < j < k`, the affine functions vanishing at `p` give a 3-dimensional subspace with a
basis all of whose Plücker coordinates are positive. -/
theorem throughPlane_tp (X : Config n 3) (hpos : AllPositive X) (hn : 3 ≤ n) (p : Fin 3 → ℝ)
    (hp : ∀ i j k : Fin n, i < j → j < k → 0 < det4 p (X i) (X j) (X k)) :
    Module.finrank ℝ (throughPlane X p) = 3 ∧
      ∃ w : Fin 3 → Fin n → ℝ, (∀ r, w r ∈ throughPlane X p) ∧
        ∀ i j k : Fin n, i < j → j < k → 0 < Matrix.det (Matrix.of fun r s => w r (![i, j, k] s)) := by
  sorry

end Laminar
