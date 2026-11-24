/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
variable {n q k : ℕ}
theorem charpoly_compressed (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) :
    (compressed s).charpoly = oddCharpoly (squaredWeights s) := by sorry
theorem collision_multiset (D D' : OrderedBlocks n q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ X₀' : Matrix (Fin k) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by sorry
end CyclicPoint.Layer7
