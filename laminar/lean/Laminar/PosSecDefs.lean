/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerDefs

/-! # Laminar, layer 7: definitions (to be frozen in `Laminar/PosSecDefs.lean`)

The totally positive configurations of the paper's `sec:sections` (`prop:positivesections`, `rem:zigzag`) and the
parts of `rem:mone` that need no amplituhedron or arrangement interface. Labels are zero-based: the paper's
`x_1, …, x_n` are `0, …, n - 1`, and the positive fill of `n = m + 4` points has the tiles `positiveTiles m`
(layer 3), `{0, j + 1, j + 2, m + 3}` for `j ≤ m`. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The colouring of the spine `x_1 x_n` of the positive fill: `true` exactly at `0` and `m + 3`. -/
def spineCol (m : ℕ) : Fin (m + 4) → Bool :=
  fun i => decide (i = 0 ∨ i = Fin.last (m + 3))

/-- The `r`-th corner edge of the spine section, in the order of `prop:positivesections`:
`x_1 x_2, …, x_1 x_(n-1)`, then `x_(n-1) x_n, …, x_2 x_n`. Zero-based, it is `(0, r + 1)` for `r ≤ m + 1` and
`(m + 3, 2m + 4 - r)` for `m + 2 ≤ r ≤ 2m + 3`, the label coloured `true` first. (The `min` only keeps the index in
range; it changes nothing for `r < 2m + 4`.) -/
def posCornerEdge (m r : ℕ) : Fin (m + 4) × Fin (m + 4) :=
  if r ≤ m + 1 then (0, ⟨min (r + 1) (m + 3), by omega⟩)
  else (Fin.last (m + 3), ⟨min (2 * m + 4 - r) (m + 3), by omega⟩)

/-- The `r`-th corner of the section by the zero set of `h`: where `h` crosses the `r`-th corner edge. -/
def posCorner {m : ℕ} (X : Config (m + 4) 3) (h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (r : ℕ) : Fin 3 → ℝ :=
  crossPt h (X (posCornerEdge m r).1) (X (posCornerEdge m r).2)

/-- The eleven-point stacked fill of `rem:mone`: `0123, 0124, 0135, 0236, 1237, 0148, 0249, 124a` (`a` is `10`). The
first two tiles form the bipyramid `01234`, and a point is stacked on each of its six faces. -/
def fill11 : Finset (Finset (Fin 11)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}, {1, 2, 3, 7}, {0, 1, 4, 8}, {0, 2, 4, 9}, {1, 2, 4, 10}}

/-- The vectors of values at the labelled points of the affine functions vanishing at `p` (`rem:mone`(a)): a subspace
of `ℝⁿ`, inside the row space of the matrix with columns `(1, x_i)`. -/
def throughPlane (X : Config n 3) (p : Fin 3 → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v | ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, f p = 0 ∧ v = fun i => f (X i)}

end Laminar

