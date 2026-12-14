/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerDefs

/-! # Laminar, layer 6 (batch 4): the frozen statements (to be frozen in `Challenge/LaminarLayer6b4.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- **Sections through a corner, pointwise** (`prop:corner`): for a colouring of points in general position and a
hull edge `uv` whose ends have different colours, a separating plane passes through `p_t`, `0 < t < 1`, iff every
straddling triple satisfies the condition at `t`. -/
theorem corner_plane_iff (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n} (huv : u ≠ v)
    (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, StrictlySeparates X h c ∧ h (edgePt X u v t) = 0) ↔ CornerCond X c u v t := by
  sorry

/-- **Sections through a corner** (`prop:corner`): the colouring is separable iff the condition holds at some point
of the open edge. -/
theorem corner_separable_iff (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n}
    (huv : u ≠ v) (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) :
    Separable X c ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, CornerCond X c u v t := by
  sorry

/-- **Sections through a corner, by the crossings** (`prop:corner`): the colouring is separable iff no condition
holds nowhere and, along `uv` from `u` to `v`, every crossing of the third kind (a condition holding on `(t_τ, 1)`)
comes strictly before every crossing of the second (one holding on `(0, t_τ)`). -/
theorem corner_separable_iff_crossings (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n}
    (huv : u ≠ v) (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) :
    Separable X c ↔
      (∀ i j k, Straddling X c u v i j k → 0 < cornerAtU X c u v i j k ∨ 0 < cornerAtV X c u v i j k) ∧
      ∀ i j k i' j' k', Straddling X c u v i j k → Straddling X c u v i' j' k' →
        cornerAtU X c u v i j k < 0 → cornerAtV X c u v i' j' k' < 0 →
          cornerT X u v i j k < cornerT X u v i' j' k' := by
  sorry

/-- **The pages of a book are in angular order** (`cor:books`): `[a y_i y_k b]` has one sign, `σ`, for all pages
`i < k`. -/
theorem book_pages_angular (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ} (hX : Realizes X (bookTiles a b y m))
    (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j) (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i k i' k', i < k → k < m → i' < k' → k' < m →
      0 < orient X ![a, y i, y k, b] * orient X ![a, y i', y k', b] := by
  sorry

/-- **Books, the first non-spine colouring** (`cor:books`): the colouring with the paper's `y_1` on the side of `a`
is separable iff all `f_ijk` are positive at some point of the spine. -/
theorem book_separable_iff_pos (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    Separable X (bookColouringA a y m) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t := by
  sorry

/-- **Books, the second non-spine colouring** (`cor:books`): the colouring with `y_1` on the side of `b` is separable
iff all `f_ijk` are negative at some point of the spine. -/
theorem book_separable_iff_neg (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    Separable X (bookColouringB a y m) ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 := by
  sorry

open Classical in
/-- **The sections of a book** (`cor:books`): the separable balanced colourings number
`2 (1 + [∃ t : f > 0] + [∃ t : f < 0])`, each counted with its exchange. -/
theorem book_sections_ncard (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    {c : Fin n → Bool | Balanced (bookTiles a b y m) c ∧ Separable X c}.ncard =
      2 * (1 + (if ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → 0 < bookF X a b y i j k t then 1 else 0)
        + (if ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j k, BookTriple m i j k → bookF X a b y i j k t < 0 then 1 else 0)) := by
  sorry

/-- **The crossings of the spine** (`cor:books`): the plane through three consecutive pages crosses the open spine. -/
theorem book_crossing_mem (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i, i + 2 < m → bookT X a b y i ∈ Set.Ioo (0 : ℝ) 1 := by
  sorry

/-- **The order of the crossings** (`cor:books`, three-term Grassmann–Plücker):
`sgn(t_(i+1) - t_i) = sgn[a b y_(i+1) y_(i+2)] sgn[y_i y_(i+1) y_(i+2) y_(i+3)]`. -/
theorem book_crossing_order (X : Config n 3) {a b : Fin n} {y : ℕ → Fin n} {m : ℕ}
    (hX : Realizes X (bookTiles a b y m)) (hab : a ≠ b) (hm : 2 ≤ m) (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (hya : ∀ i < m, y i ≠ a ∧ y i ≠ b) :
    ∀ i, i + 3 < m →
      SignType.sign (bookT X a b y (i + 1) - bookT X a b y i) =
        SignType.sign (orient X ![a, b, y (i + 1), y (i + 2)]) *
          SignType.sign (orient X ![y i, y (i + 1), y (i + 2), y (i + 3)]) := by
  sorry

end Laminar
