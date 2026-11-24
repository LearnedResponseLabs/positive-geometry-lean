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
theorem rank_three_value (D : OrderedBlocks n q) (hq : 3 ≤ q) :
    ∃ X₀ : Matrix (Fin 3) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      0 < part X₀ ∧ (oddRootPoly (sizes D)).eval (part X₀ / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (sizes D)).eval t = 0 → t ≤ part X₀ / n := by sorry
theorem oddRootPoly_ones (hn : 3 ≤ n) :
    (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval (Layer6.cyclicValue 3 n / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval t = 0 → t ≤ Layer6.cyclicValue 3 n / n := by sorry
end CyclicPoint.AllRank
