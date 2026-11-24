/- SPDX-License-Identifier: Apache-2.0
L1 coordinate definitions. L0 and TP sorted-subset conventions are unchanged. -/
import CyclicPoint.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Relation
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
/-- Integer labels permit disjoint perturbations without finite-index casts. -/
def signEntry (i j : ℤ) : ℝ := if i < j then 1 else if j < i then -1 else 0
def orderedSign {r : ℕ} (x y : Fin r → ℤ) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b => signEntry (x a) (y b)
def belowCount {r : ℕ} (x y : Fin r → ℤ) (a : Fin r) : ℕ :=
  (Finset.univ.filter fun b => y b < x a).card
def alternating {r : ℕ} (x y : Fin r → ℤ) : Prop :=
  (∀ a, belowCount x y a = a.val) ∨ (∀ a, belowCount x y a = a.val + 1)
def perturbed {r : ℕ} (x y : Fin r → ℤ) (e : Fin r → Bool) (b : Fin r) : ℤ :=
  3 * y b + if ∃ a, x a = y b then (if e b then 1 else -1) else 0
def tieAverage {r : ℕ} (x y : Fin r → ℤ) : ℝ :=
  (∑ e : Fin r → Bool, (orderedSign (fun a => 3 * x a) (perturbed x y e)).det) /
    (2 : ℝ)^r
def compound {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Bases n r) (Bases n r) ℝ :=
  fun I J => (M.submatrix (TP.index I) (TP.index J)).det
def exchange {n r : ℕ} (I J : Bases n r) : Prop := (I.1 \ J.1).card = 1
def minorScale {n r : ℕ} (s : Fin n → ℝ) (I : Bases n r) : ℝ :=
  ∏ a, s (TP.index I a)
/-- Fin zero is star; original position a becomes a.succ. -/
def starBorder {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (v u : Fin r → ℝ) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  Fin.cons (Fin.cons 0 u) (fun a => Fin.cons (-v a) (B a))
def cofactor {k : ℕ} (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (v u : Fin (k+1) → ℝ) : ℝ :=
  ∑ a, ∑ b, (-1 : ℝ)^(a.val+b.val) * v a * u b *
    (B.submatrix a.succAbove b.succAbove).det
def contracted {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    Matrix (Bases n (k+1)) (Bases n (k+1)) ℝ :=
  fun I J => cofactor (M.submatrix (TP.index I) (TP.index J))
    (g ∘ TP.index I) (g ∘ TP.index J)
/-- Signed deletion in the increasing basis; k=0 gives ordinary contraction. -/
def iota {n k : ℕ} (g : Fin n → ℝ) : Matrix (Bases n k) (Bases n (k+1)) ℝ :=
  fun H I => ∑ a : Fin (k+1), if H.1 = I.1.erase (TP.index I a)
    then (-1 : ℝ)^a.val * g (TP.index I a) else 0
def epsilon {n k : ℕ} (g : Fin n → ℝ) : Matrix (Bases n (k+1)) (Bases n k) ℝ :=
  (iota g).transpose
def normSq {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i, g i * g i
def projection {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then 1 else 0) - g i * g j / normSq g
end CyclicPoint.Layer1
