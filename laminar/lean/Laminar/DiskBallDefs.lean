/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskDefs

/-! # Laminar, layer 6 (batch 3): definitions

The glued quadrilaterals of the paper's `prop:disks`(b) as a topological disk, for every balanced colouring of a
stacked fill in general position, separable or not. Batch 2a proved the disk's combinatorics and its embedded
quadrilaterals, and the topology only for a plane section of a separable colouring. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The level set at `1/2` of the colouring's piecewise-affine function: the union of the quadrilaterals of the
tiles (the paper's `prop:disks`(b), with the colours exchanged). -/
def levelDisk (X : Config n 3) (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Set (Fin 3 → ℝ) :=
  ⋃ T ∈ K, tileLevel X T c

/-- The part of the level set on the hull facets: on each hull facet (a face in exactly one tile, coloured two
against one) the segment joining the midpoints of its two edges of mixed colour. -/
def diskRim (X : Config n 3) (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Set (Fin 3 → ℝ) :=
  ⋃ F ∈ boundaryFaces K, tileLevel X F c

end Laminar
