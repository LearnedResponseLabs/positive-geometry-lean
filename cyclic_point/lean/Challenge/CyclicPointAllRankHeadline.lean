/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q k m r : ℕ}
theorem collision_multiset (D D' : OrderedBlocks n q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ X₀' : Matrix (Fin k) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by sorry
end CyclicPoint.AllRank
