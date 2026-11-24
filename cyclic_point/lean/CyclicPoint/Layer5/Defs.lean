/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer5
/-- No two indices lie in one block. -/
def Separated {n q k : ℕ} (D : OrderedBlocks n q) (I : Bases n k) : Prop :=
  ∀ a b : Fin k, D.block (TP.index I a) = D.block (TP.index I b) → a = b
instance {n q k : ℕ} (D : OrderedBlocks n q) (I : Bases n k) : Decidable (Separated D I) :=
  inferInstanceAs (Decidable (∀ a b : Fin k, D.block (TP.index I a) = D.block (TP.index I b) → a = b))
/-- The open collision cell specified by its exact Plücker signs. -/
def CollisionCell {n q k : ℕ} (D : OrderedBlocks n q) (X : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ I : Bases n k, (Separated D I → 0 < plucker X I) ∧ (¬ Separated D I → plucker X I = 0)
def collisionMatrix {n q k : ℕ} (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ)
    (w : Fin n → ℝ) : Matrix (Fin k) (Fin n) ℝ := fun i j => w j * Y i (D.block j)
def blockMean {n q : ℕ} (D : OrderedBlocks n q) (w : Fin n → ℝ) : Fin n → ℝ := fun j =>
  (∑ i ∈ Finset.univ.filter (fun i => D.block i = D.block j), w i) / (blockSize D (D.block j) : ℝ)
def blockWeights {n q : ℕ} (D : OrderedBlocks n q) : Fin q → ℝ :=
  fun a => Real.sqrt (blockSize D a : ℝ)
def unreduce {n q k : ℕ} (D : OrderedBlocks n q) (Z : Matrix (Fin k) (Fin q) ℝ) :
    Matrix (Fin k) (Fin n) ℝ := fun i j => Z i (D.block j) / blockWeights D (D.block j)
def weightedPart {q k : ℕ} (s : Fin q → ℝ) (Z : Matrix (Fin k) (Fin q) ℝ) : ℝ :=
  (∑ J : Bases q k, coefficient s J * plucker Z J)^2 / (Z * Z.transpose).det
def SeamCell {n q k : ℕ} (D : OrderedBlocks n q) (r : ℕ) (X : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  CollisionCell D (twistedShift^[r] X)
/-- Columns zero and one collide, with all other blocks singleton. -/
def adjacentBlocks (n : ℕ) : OrderedBlocks (n+3) (n+2) where
  block j := ⟨j.val - 1, by omega⟩
  monotone := by intro i j h; exact Nat.sub_le_sub_right h 1
  onto := by
    intro a
    refine ⟨⟨a.val + 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp
end CyclicPoint.Layer5
