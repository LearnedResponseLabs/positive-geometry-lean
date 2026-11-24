/- SPDX-License-Identifier: Apache-2.0
   Ordered minor conventions imported from the Apache-2.0 TP library. -/
import PG.LinearAlgebra.FiniteDefs
import TP.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
noncomputable section
open scoped BigOperators
namespace CyclicPoint
abbrev Bases (n k : ℕ) := TP.Subset n k
def plucker {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (I : Bases n k) : ℝ :=
  (X.submatrix id (TP.index I)).det
def bases (n k : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
def part {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  PG.participation (bases n k) (TP.maxMinor X)
def FullRowRank {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  Function.Injective (fun a : Fin k → ℝ => fun j => ∑ i, a i * X i j)
def PositiveMaximal {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ I : Bases n k, 0 < plucker X I
def SamePlane {n k : ℕ} (X Y : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  Submodule.span ℝ (Set.range X) = Submodule.span ℝ (Set.range Y)
def signMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i < j then 1 else if j < i then -1 else 0
/-- Star is the none index, first in the intended order. -/
def border {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none, none => 0
  | none, some j => b j
  | some i, none => -b i
  | some i, some j => B i j
def weightedSign {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal s * signMatrix n * Matrix.diagonal s
def distinguished {n : ℕ} (s : Fin n → ℝ) : Fin n → ℝ := s
def coefficient {n k : ℕ} (s : Fin n → ℝ) (I : Bases n k) : ℝ := ∏ j ∈ I.1, s j
/-- A monotone surjection records consecutive nonempty blocks, including singletons. -/
structure OrderedBlocks (n q : ℕ) where
  block : Fin n → Fin q
  monotone : Monotone block
  onto : Function.Surjective block
def blockSize {n q : ℕ} (D : OrderedBlocks n q) (a : Fin q) : ℕ :=
  (Finset.univ.filter fun j => D.block j = a).card
def endpointMatrix {n k : ℕ} (D : OrderedBlocks n k) : Matrix (Fin k) (Fin n) ℝ :=
  fun a j => if a = D.block j then 1 else 0
def Transversal {n k : ℕ} (D : OrderedBlocks n k) (I : Bases n k) : Prop :=
  ∀ a, D.block (TP.index I a) = a
/-- Apache-2.0 port of TP.NecklaceDefs.twShift; the TP object is unavailable locally. -/
def twistedShift {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  fun a j => (if j.val + 1 = n then (-1 : ℝ) ^ (k - 1) else 1) * X a (finRotate n j)
instance {n k : ℕ} (D : OrderedBlocks n k) (I : Bases n k) : Decidable (Transversal D I) :=
  inferInstanceAs (Decidable (∀ a, D.block (TP.index I a) = a))
def support {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) : Finset (Finset (Fin n)) :=
  (bases n k).filter fun I => TP.maxMinor X I ≠ 0
end CyclicPoint
