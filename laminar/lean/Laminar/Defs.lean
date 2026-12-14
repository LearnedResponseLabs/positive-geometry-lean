/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! # Laminar, layer 0: definitions (to be frozen in `Laminar/Defs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

/-- A labelled configuration: `n` points of `ℝ^k`, point `i` at `X i`. -/
abbrev Config (n k : ℕ) := Fin n → Fin k → ℝ

/-- The homogeneous matrix of `k + 1` points: row `i` is `(1, y i)`. -/
def homog {k : ℕ} (y : Fin (k + 1) → Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i => Fin.cons 1 (y i)

/-- The orientation of an ordered `(k + 1)`-tuple of labels: its homogeneous determinant. -/
def orient {n k : ℕ} (X : Config n k) (s : Fin (k + 1) → Fin n) : ℝ :=
  (homog (X ∘ s)).det

/-- General position: every set of at most `k + 1` labels is affinely independent. In particular the labelled points
are distinct. -/
def GeneralPosition {n k : ℕ} (X : Config n k) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ k + 1 → AffineIndependent ℝ (fun i : s => X i)

/-- Convex position: no labelled point lies in the convex hull of the other labelled points. -/
def ConvexPosition {n k : ℕ} (X : Config n k) : Prop :=
  ∀ i, X i ∉ convexHull ℝ (X '' {j | j ≠ i})

/-- The convex hull of a configuration. -/
def hull {n k : ℕ} (X : Config n k) : Set (Fin k → ℝ) :=
  convexHull ℝ (Set.range X)

/-- A colouring is strictly separable: some affine function is positive on the points coloured `true` and negative
on the points coloured `false`. -/
def Separable {n k : ℕ} (X : Config n k) (col : Fin n → Bool) : Prop :=
  ∃ (a : Fin k → ℝ) (b : ℝ), ∀ i,
    (col i = true → 0 < a ⬝ᵥ X i + b) ∧ (col i = false → a ⬝ᵥ X i + b < 0)

/-- The coefficients of the affine dependence of `k + 2` labelled points: coefficient `i` is `(-1)^i` times the
orientation of the other `k + 1` (Cramer's rule). -/
def circuitCoeff {n k : ℕ} (X : Config n k) (s : Fin (k + 2) → Fin n) (i : Fin (k + 2)) : ℝ :=
  (-1) ^ (i : ℕ) * orient X (s ∘ i.succAbove)

/-- Sign changes of a sign sequence, ignoring zeros. -/
def var {n : ℕ} (σ : Fin n → SignType) : ℕ :=
  let l := (List.ofFn σ).filter (· ≠ 0)
  (l.zip l.tail).countP (fun p => p.1 ≠ p.2)

/-- Maximum variation: the most sign changes over all ways of replacing the zeros by nonzero signs. -/
def maxVar {n : ℕ} (σ : Fin n → SignType) : ℕ :=
  ((Finset.univ : Finset (Fin n → SignType)).filter
    fun τ => (∀ i, τ i ≠ 0) ∧ ∀ i, σ i ≠ 0 → τ i = σ i).sup var


end Laminar
