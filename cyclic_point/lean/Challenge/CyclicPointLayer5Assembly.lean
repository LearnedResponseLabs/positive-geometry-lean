/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k m : ℕ}
theorem collision_clean (D : OrderedBlocks n k) (hk : 1 ≤ k) :
    CollisionCell D (endpointMatrix D) ∧ part (endpointMatrix D) = (∏ a, blockSize D a : ℕ) ∧
    ∀ X, CollisionCell D X → part X ≤ part (endpointMatrix D) ∧
      (part X = part (endpointMatrix D) ↔ SamePlane X (endpointMatrix D)) := by sorry
theorem collision_even (D : OrderedBlocks n q) (hm : 1 ≤ m) (hq : 2*m < q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (weightedSign (blockWeights D))) Q) :
    ∃ X₀ : Matrix (Fin (2*m)) (Fin n) ℝ, CollisionCell D X₀ ∧
      SamePlane X₀ (unreduce D Q.transpose) ∧
      part X₀ = (Q.transpose * weightedSign (blockWeights D) * Q).det ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by sorry
theorem collision_odd (D : OrderedBlocks n q) (hm : 1 ≤ m) (hq : 2*m+1 < q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed (blockWeights D))) Q) :
    ∃ X₀ : Matrix (Fin (2*m+1)) (Fin n) ℝ, CollisionCell D X₀ ∧
      SamePlane X₀ (unreduce D (lineFrame (blockWeights D) Q).transpose) ∧
      part X₀ = (n : ℝ) * (Q.transpose * compressed (blockWeights D) * Q).det ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by sorry
theorem collision (D : OrderedBlocks n q) (hk : 2 ≤ k) (hkq : k ≤ q) :
    ∃ X₀ : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X₀ ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by sorry
theorem adjacent_collision (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n+2) :
    ∃ X₀ : Matrix (Fin k) (Fin (n+3)) ℝ, CollisionCell (adjacentBlocks n) X₀ ∧
      ∀ X, CollisionCell (adjacentBlocks n) X → part X ≤ part X₀ ∧
        (part X = part X₀ ↔ SamePlane X X₀) := by sorry
theorem part_twistedShift (X : Matrix (Fin k) (Fin n) ℝ) : part (twistedShift X) = part X := by sorry
theorem samePlane_twistedShift (X Y : Matrix (Fin k) (Fin n) ℝ) :
    SamePlane (twistedShift X) (twistedShift Y) ↔ SamePlane X Y := by sorry
theorem twistedShift_iterate (X : Matrix (Fin k) (Fin n) ℝ) :
    twistedShift^[n] X = ((-1 : ℝ)^(k-1)) • X := by sorry
theorem collision_seam (D : OrderedBlocks n q) (r : ℕ) (hk : 2 ≤ k) (hkq : k ≤ q) :
    ∃ X₀ : Matrix (Fin k) (Fin n) ℝ, SeamCell D r X₀ ∧
      ∀ X, SeamCell D r X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by sorry
/-- Fixedness under a participation-preserving self-map, as a corollary of uniqueness. -/
theorem collision_fixed (D : OrderedBlocks n q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ : Matrix (Fin k) (Fin n) ℝ) (hX₀ : CollisionCell D X₀)
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (T : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ)
    (hT : ∀ X, CollisionCell D X → CollisionCell D (T X))
    (hTp : ∀ X, CollisionCell D X → part (T X) = part X) : SamePlane (T X₀) X₀ := by sorry
end CyclicPoint.Layer5
