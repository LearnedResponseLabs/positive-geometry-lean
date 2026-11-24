/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer1.Defs
import Mathlib.Data.Real.Sqrt
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3
def Orthonormal {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Q.transpose * Q = 1
def pluckerOf {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (I : Bases n r) : ℝ :=
  (Q.submatrix (TP.index I) id).det
def columnSpace {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) : Set (Fin n → ℝ) :=
  Set.range Q.mulVec
def perpendicular {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ y ∈ columnSpace Q, dotProduct x y = 0
def quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)
/-- Strict separation is vacuous at full dimension, as required. -/
def IsTopEigenspace {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  A.IsSymm ∧ Orthonormal Q ∧
  (∃ D : Matrix (Fin r) (Fin r) ℝ, A * Q = Q * D) ∧
  ∀ y ∈ columnSpace Q, ∀ x, perpendicular Q x → y ≠ 0 → x ≠ 0 →
    quadratic A x * dotProduct y y < quadratic A y * dotProduct x x
def OneStrictSign {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ I, 0 < pluckerOf Q I) ∨ (∀ I, pluckerOf Q I < 0)
def compressed {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Layer1.projection s * weightedSign s * Layer1.projection s
def gram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M.transpose * M
def lineFrame {n r : ℕ} (g : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin (r+1)) ℝ :=
  fun i => Fin.cons (g i / Real.sqrt (Layer1.normSq g)) (Q i)
def columnsPerp {n r : ℕ} (g : Fin n → ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ j, ∑ i, g i * Q i j = 0
/-- Pair values are indexed from zero; the unmatched last coordinate is zero. -/
def pairBlock (n : ℕ) (σ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if Even i.val ∧ i.val + 1 = j.val then σ (i.val / 2)
    else if Even j.val ∧ j.val + 1 = i.val then -σ (j.val / 2) else 0
def PairBasis {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ) : Prop :=
  Orthonormal U ∧ M * U = U * pairBlock n σ ∧
  (∀ a, a < n / 2 → 0 < σ a) ∧
  (∀ a b, a ≤ b → b < n / 2 → σ b ≤ σ a)
def OddPairBasis {n : ℕ} (s : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin (n-1)) ℝ) (σ : ℕ → ℝ) : Prop :=
  Orthonormal (lineFrame s V) ∧ columnsPerp s V ∧
  compressed s * V = V * pairBlock (n-1) σ ∧
  (∀ a, a < (n-1) / 2 → 0 < σ a) ∧
  (∀ a b, a ≤ b → b < (n-1) / 2 → σ b ≤ σ a)
def StrictCutoff (d m : ℕ) (σ : ℕ → ℝ) : Prop :=
  m < d / 2 → σ m < σ (m-1)
def firstColumns {n d r : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (h : r ≤ d) :
    Matrix (Fin n) (Fin r) ℝ := U.submatrix id (Fin.castLE h)
end CyclicPoint.Layer3
