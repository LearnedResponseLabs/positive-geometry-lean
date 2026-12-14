/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionDefs

/-! # Laminar, layer 6: definitions

The disk of the paper's `prop:disks`(b) as finite incidence data and embedded geometry, and the boundary order of
`prop:sections`, for a stacked fill by tetrahedra and a balanced colouring. By design, the
disk is stated through its combinatorics and its embedded quadrilaterals, not as a topological disk; the topology is
proved here only for a plane section of a separable colouring. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The hull facets of a stacked fill, abstractly: the faces (three labels) lying in exactly one tile. The same set
as in layer 5's `tetStack_boundary_ncard`. -/
def boundaryFaces (K : Finset (Finset (Fin n))) : Set (Finset (Fin n)) :=
  {F | F.card = 3 ∧ ∃! T, T ∈ K ∧ F ⊆ T}

/-- The tile edges whose ends have different colours. The same set as in layer 5's `mixed_edge_ncard`. -/
def mixedEdges (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Set (Finset (Fin n)) :=
  {e | e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b}

/-- The dual graph of the tiles: two tiles are adjacent when they share a face (three labels). For a stacked fill
this is the split tree without its leaves. -/
def tileGraph (K : Finset (Finset (Fin n))) : SimpleGraph K :=
  SimpleGraph.fromRel fun T T' => (T.1 ∩ T'.1).card = 3

/-- The level set at `1/2` of the affine function on the tile `T` taking the value `1` at the labels coloured `true`
and `0` at the others (the paper's `prop:disks`(b), with the colours exchanged): the points of the tile whose
barycentric weights on its `true` labels sum to `1/2`. -/
def tileLevel (X : Config n 3) (T : Finset (Fin n)) (c : Fin n → Bool) : Set (Fin 3 → ℝ) :=
  {x | ∃ w : Fin n → ℝ, (∀ a ∈ T, 0 ≤ w a) ∧ ∑ a ∈ T, w a = 1 ∧
    ∑ a ∈ T.filter (fun a => c a = true), w a = 1 / 2 ∧ x = ∑ a ∈ T, w a • X a}

/-- The midpoints of the edges of mixed colour among the labels `S`. -/
def mixedMidpoints (X : Config n 3) (S : Finset (Fin n)) (c : Fin n → Bool) : Set (Fin 3 → ℝ) :=
  {q | ∃ a ∈ S, ∃ b ∈ S, c a = true ∧ c b = false ∧ q = midpoint ℝ (X a) (X b)}

end Laminar

