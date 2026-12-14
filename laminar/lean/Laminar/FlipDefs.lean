/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

/-! # Laminar, layer 8: definitions (to be frozen in `Laminar/FlipDefs.lean`)

Flips and exchange algebra: the paper's `rem:flips` (rows LTC-27, LTC-28 and LTC-29). Labels are zero-based: the
paper's edge `{1, n}` is `{0, n - 1}` here, and its `x_1, …, x_n` are `X 0, …, X (n - 1)`. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- An interior face of the tile set `T` between two simplex tiles (the paper's `rem:flips`): `t₁` and `t₂` are
distinct tiles of `k + 1` labels sharing `k`. Their union, the merged cell, has `k + 2` labels. -/
def InteriorFace (k : ℕ) (T : Finset (Finset (Fin n))) (t₁ t₂ : Finset (Fin n)) : Prop :=
  t₁ ∈ T ∧ t₂ ∈ T ∧ t₁ ≠ t₂ ∧ t₁.card = k + 1 ∧ t₂.card = k + 1 ∧ (t₁ ∩ t₂).card = k

/-- The re-split of the merged cell `t₁ ∪ t₂` along the pair `{x, y}`: the tiles without `x` and without `y` replace
`t₁` and `t₂`. -/
def resplit (T : Finset (Finset (Fin n))) (t₁ t₂ : Finset (Fin n)) (x y : Fin n) : Finset (Finset (Fin n)) :=
  insert ((t₁ ∪ t₂).erase x) (insert ((t₁ ∪ t₂).erase y) ((T.erase t₁).erase t₂))

/-- The flips of the interior face of `t₁` and `t₂` (the paper's `rem:flips`: contracting the face merges the two
tiles into one cell, and a flip re-splits that cell so that the result is again a laminar tiling): the pairs `{x, y}`
of labels of the merged cell, other than the pair `t₁ ∆ t₂` it is split along now, whose re-split is a laminar tiling
of the configuration. A face with no flip is frozen. -/
def flipPairs {k : ℕ} (X : Config n k) (T : Finset (Finset (Fin n))) (t₁ t₂ : Finset (Fin n)) :
    Set (Finset (Fin n)) :=
  {p | ∃ x ∈ t₁ ∪ t₂, ∃ y ∈ t₁ ∪ t₂, x ≠ y ∧ p = {x, y} ∧ p ≠ symmDiff t₁ t₂ ∧
    ∃ Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ (resplit T t₁ t₂ x y) Sp}

/-- `T'` comes from `T` by one flip: the edges of the flip graph of laminar tilings. -/
def FlipAdj {k : ℕ} (X : Config n k) (T T' : Finset (Finset (Fin n))) : Prop :=
  ∃ (t₁ t₂ : Finset (Fin n)) (x y : Fin n), InteriorFace k T t₁ t₂ ∧ {x, y} ∈ flipPairs X T t₁ t₂ ∧
    T' = resplit T t₁ t₂ x y

/-- A triangulation of the configuration by simplices with vertices among its labels: tiles of `k + 1` labels whose
hulls cover the hull of the configuration and have pairwise disjoint interiors. -/
def IsTriangulation {k : ℕ} (X : Config n k) (T : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ T, t.card = k + 1) ∧ Fills X Finset.univ T ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (interior (convexHull ℝ (X '' (t₁ : Set (Fin n)))))
        (interior (convexHull ℝ (X '' (t₂ : Set (Fin n)))))

/-- The pair `{x, y}` splits the cell `C`: an affine form vanishing on the other labels of `C` is positive at `x` and
negative at `y`. For a cell of `k + 2` labels in general position this is layer 1's `SplitPair`. -/
def PairSplits {k : ℕ} (X : Config n k) (C : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ c ∈ C, c ≠ x → c ≠ y → g (X c) = 0) ∧ 0 < g (X x) ∧ g (X y) < 0

/-- The split of the cell `C` along the pair `{x, y}` covers it: the simplices without `x` and without `y` cover its
hull, leaving no pocket. -/
def PairCovers {k : ℕ} (X : Config n k) (C : Finset (Fin n)) (x y : Fin n) : Prop :=
  convexHull ℝ (X '' (C : Set (Fin n))) =
    convexHull ℝ (X '' ((C.erase x : Finset (Fin n)) : Set (Fin n))) ∪
      convexHull ℝ (X '' ((C.erase y : Finset (Fin n)) : Set (Fin n)))

/-- The minor `Δ(z, i, j) = det(x_i - z, x_j - z)` of a planar configuration seen from the point `z`. -/
def delta (X : Config n 2) (z : Fin 2 → ℝ) (i j : Fin n) : ℝ :=
  (X i 0 - z 0) * (X j 1 - z 1) - (X i 1 - z 1) * (X j 0 - z 0)

/-- The side of the point `r` relative to the line from `p` to `q` in the plane: positive on its left. -/
def side2 (p q r : Fin 2 → ℝ) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- The point `z` lies beyond the edge `{0, n - 1}` of the polygon and beneath every other edge `{i, i + 1}`: strictly
across the line of the edge `{0, n - 1}` from every other label, and, for the line of each edge `{i, i + 1}`, strictly
on the side of every other label. -/
def BeyondLastEdge {m : ℕ} (X : Config (m + 3) 2) (z : Fin 2 → ℝ) : Prop :=
  (∀ c : Fin (m + 3), c ≠ 0 → c ≠ Fin.last (m + 2) →
      side2 (X 0) (X (Fin.last (m + 2))) z * side2 (X 0) (X (Fin.last (m + 2))) (X c) < 0) ∧
    ∀ (i : Fin (m + 2)) (c : Fin (m + 3)), c ≠ i.castSucc → c ≠ i.succ →
      0 < side2 (X i.castSucc) (X i.succ) z * side2 (X i.castSucc) (X i.succ) (X c)

/-- The minor `[z a b c] = det(x_a - z, x_b - z, x_c - z)` of a configuration in `ℝ³` seen from the point `z`. -/
def delta3 (X : Config n 3) (z : Fin 3 → ℝ) (a b c : Fin n) : ℝ :=
  Matrix.det (Matrix.of ![X a - z, X b - z, X c - z])

/-- The moment curve in `ℝ³` at the parameters `t`. -/
def momentCurve (t : Fin n → ℝ) : Config n 3 :=
  fun i => ![t i, t i ^ 2, t i ^ 3]

/-- The cells of the upper hull of the lift `x_i ↦ (x_i, h_i)`: four-label sets whose lifted points span a hyperplane
of `ℝ⁴` with every other lifted point strictly below it. -/
def upperLiftCells (X : Config n 3) (h : Fin n → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S => S.card = 4 ∧
    ∃ (a : Fin 3 → ℝ) (b : ℝ), (∀ s ∈ S, a ⬝ᵥ X s + b = h s) ∧ ∀ j ∉ S, h j < a ⬝ᵥ X j + b


end Laminar
