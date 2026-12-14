/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeDefs
import Laminar.SectionDefs
import Laminar.StackFacesDefs

/-! # Laminar, layer 6 (batch 4): definitions (to be frozen in `Laminar/CornerDefs.lean`)

Sections through a corner (`prop:corner`) and the books corollary (`cor:books`) of the paper's `sec:sections`. Labels
are zero-based, and so are pages: the paper's page `y_(i+1)` is `y i` here. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The determinant `[p q r s]` of four points of `ℝ³`: rows `(1, p)`, `(1, q)`, `(1, r)`, `(1, s)`. On labelled
points it is `orient`. -/
def det4 (p q r s : Fin 3 → ℝ) : ℝ :=
  (homog ![p, q, r, s]).det

/-- The point `p_t = (1 - t) u + t v` of the edge from `X u` to `X v`. -/
def edgePt (X : Config n 3) (u v : Fin n) (t : ℝ) : Fin 3 → ℝ :=
  (1 - t) • X u + t • X v

/-- The angular order around the edge `uv`: `z` comes before `w` when `[u v z w] > 0`. Around a hull edge of a
configuration in general position it is a strict total order on the other labels. -/
def AngLt (X : Config n 3) (u v z w : Fin n) : Prop :=
  0 < orient X ![u, v, z, w]

/-- A straddling triple around the edge `uv` (`prop:corner`): three labels other than `u` and `v`, in angular order,
the outer two of one colour and the middle one of the other. -/
def Straddling (X : Config n 3) (c : Fin n → Bool) (u v i j k : Fin n) : Prop :=
  i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v ∧ k ≠ u ∧ k ≠ v ∧
    AngLt X u v i j ∧ AngLt X u v j k ∧ c i = c k ∧ c j ≠ c i

/-- The end of the edge `uv` with the colour of `j` (one of the two when `u` and `v` have different colours). -/
def colourEnd (c : Fin n → Bool) (u v j : Fin n) : Fin n :=
  if c u = c j then u else v

/-- The condition of `prop:corner` at `t`: for every straddling triple `i, j, k`, the point `X j` lies strictly on the
side of the plane through `p_t`, `X i` and `X k` that contains the end of `uv` of the colour of `j`. -/
def CornerCond (X : Config n 3) (c : Fin n → Bool) (u v : Fin n) (t : ℝ) : Prop :=
  ∀ i j k, Straddling X c u v i j k →
    0 < det4 (edgePt X u v t) (X i) (X k) (X j) * det4 (edgePt X u v t) (X i) (X k) (X (colourEnd c u v j))

/-- The sign factor of the end of the colour of `j`: `[v i k u]` if that end is `u`, `[u i k v]` if it is `v`. For
`0 < t < 1`, that end's side of the plane through `p_t`, `X i`, `X k` has the sign of this factor. -/
def cornerW (X : Config n 3) (c : Fin n → Bool) (u v i j k : Fin n) : ℝ :=
  if c u = c j then orient X ![v, i, k, u] else orient X ![u, i, k, v]

/-- The affine function of `t` of the triple's condition at `u` (`t = 0`), up to a positive factor:
`[u i k j]` times `cornerW`. The condition holds at `t ∈ (0, 1)` iff `(1 - t) cornerAtU + t cornerAtV > 0`. -/
def cornerAtU (X : Config n 3) (c : Fin n → Bool) (u v i j k : Fin n) : ℝ :=
  orient X ![u, i, k, j] * cornerW X c u v i j k

/-- The same at `v` (`t = 1`): `[v i k j]` times `cornerW`. -/
def cornerAtV (X : Config n 3) (c : Fin n → Bool) (u v i j k : Fin n) : ℝ :=
  orient X ![v, i, k, j] * cornerW X c u v i j k

/-- The point `t_τ` where the plane through `X i`, `X j`, `X k` meets the line `uv`, as the parameter of `p_t`. -/
def cornerT (X : Config n 3) (u v i j k : Fin n) : ℝ :=
  orient X ![u, i, k, j] / (orient X ![u, i, k, j] - orient X ![v, i, k, j])

/-- The book with spine `a b` and pages `y 0, …, y (m - 1)`: the tiles `{a, b, y i, y (i + 1)}` for `i + 1 < m`. -/
def bookTiles (a b : Fin n) (y : ℕ → Fin n) (m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (m - 1)).image fun i => {a, b, y i, y (i + 1)}

/-- A book triple (`cor:books`): pages `i < j < k < m` with `j - i` and `k - j` odd. -/
def BookTriple (m i j k : ℕ) : Prop :=
  i < j ∧ j < k ∧ k < m ∧ Odd (j - i) ∧ Odd (k - j)

/-- The sign `σ = sgn [a y_0 y_1 b]` of the book, as a real number (`±1` in general position). -/
def bookSign (X : Config n 3) (a b : Fin n) (y : ℕ → Fin n) : ℝ :=
  ((SignType.sign (orient X ![a, y 0, y 1, b]) : SignType) : ℝ)

/-- The paper's `f_ijk(t) = (-1)^j σ [p_t y_i y_k y_j]` for one-based pages, here zero-based:
`(-1)^(j + 1) σ [p_t y_i y_k y_j]`, with `p_t = (1 - t) a + t b` on the spine. -/
def bookF (X : Config n 3) (a b : Fin n) (y : ℕ → Fin n) (i j k : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ (j + 1) * bookSign X a b y * det4 (edgePt X a b t) (X (y i)) (X (y k)) (X (y j))

/-- The non-spine colouring of the book with the paper's `y_1` (here `y 0`) on the side of `a`: `a` and the even
pages coloured `true`, `b` and the odd pages `false`. -/
def bookColouringA (a : Fin n) (y : ℕ → Fin n) (m : ℕ) : Fin n → Bool :=
  fun x => decide (x = a ∨ ∃ i < m, Even i ∧ y i = x)

/-- The other non-spine colouring: `a` and the odd pages coloured `true`, so that `y 0` is on the side of `b`. -/
def bookColouringB (a : Fin n) (y : ℕ → Fin n) (m : ℕ) : Fin n → Bool :=
  fun x => decide (x = a ∨ ∃ i < m, Odd i ∧ y i = x)

/-- The point `t_i` where the plane through `y_i`, `y_(i+1)`, `y_(i+2)` meets the line of the spine `ab`, as the
parameter of `p_t`. -/
def bookT (X : Config n 3) (a b : Fin n) (y : ℕ → Fin n) (i : ℕ) : ℝ :=
  orient X ![a, y i, y (i + 1), y (i + 2)] /
    (orient X ![a, y i, y (i + 1), y (i + 2)] - orient X ![b, y i, y (i + 1), y (i + 2)])

end Laminar
