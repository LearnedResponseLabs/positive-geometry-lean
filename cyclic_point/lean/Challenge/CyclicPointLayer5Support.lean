/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer5
variable {n q k : ℕ}
theorem separated_strictMono {D : OrderedBlocks n q} {I : Bases n k} (h : Separated D I) :
    StrictMono (fun a => D.block (TP.index I a)) := by sorry
theorem collision_minor (D : OrderedBlocks n q) (Y : Matrix (Fin k) (Fin q) ℝ) (w : Fin n → ℝ) (I : Bases n k) :
    plucker (collisionMatrix D Y w) I = if Separated D I then
      (∏ a, w (TP.index I a)) * (Y.submatrix id (fun a => D.block (TP.index I a))).det else 0 := by sorry
theorem collisionCell_iff (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q) (X : Matrix (Fin k) (Fin n) ℝ) :
    CollisionCell D X ↔ ∃ Y w, PositiveMaximal Y ∧ (∀ j, 0 < w j) ∧ X = collisionMatrix D Y w := by sorry
theorem blockAveraging (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q)
    (Y : Matrix (Fin k) (Fin q) ℝ) (hY : PositiveMaximal Y) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    CollisionCell D (collisionMatrix D Y (blockMean D w)) ∧
    part (collisionMatrix D Y w) ≤ part (collisionMatrix D Y (blockMean D w)) ∧
    (part (collisionMatrix D Y w) = part (collisionMatrix D Y (blockMean D w)) ↔
      ∀ i j, D.block i = D.block j → w i = w j) := by sorry
theorem unreduce_part (D : OrderedBlocks n q) (Z : Matrix (Fin k) (Fin q) ℝ) :
    part (unreduce D Z) = weightedPart (blockWeights D) Z := by sorry
theorem unreduce_cell (D : OrderedBlocks n q) (hkq : k ≤ q) (Z : Matrix (Fin k) (Fin q) ℝ)
    (hZ : PositiveMaximal Z) : CollisionCell D (unreduce D Z) := by sorry
theorem unreduce_samePlane (D : OrderedBlocks n q) (Z W : Matrix (Fin k) (Fin q) ℝ) :
    SamePlane (unreduce D Z) (unreduce D W) ↔ SamePlane Z W := by sorry
end CyclicPoint.Layer5
