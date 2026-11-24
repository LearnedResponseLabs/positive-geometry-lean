/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
variable {n q k : ℕ}
theorem rank_two_value (D : OrderedBlocks n q) (hq : 2 ≤ q) :
    ∃ X₀ : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      0 < part X₀ ∧ (rankTwoPoly (sizes D)).eval (part X₀) = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (sizes D)).eval t = 0 → t ≤ part X₀ := by sorry
theorem rank_two_multiset (D D' : OrderedBlocks n q) (hq : 2 ≤ q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (X₀ X₀' : Matrix (Fin 2) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by sorry
theorem rankTwoPoly_ones (hn : 2 ≤ n) :
    (rankTwoPoly (fun _ : Fin n => (1 : ℝ))).eval (Layer6.cyclicValue 2 n) = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (fun _ : Fin n => (1 : ℝ))).eval t = 0 → t ≤ Layer6.cyclicValue 2 n := by sorry
end CyclicPoint.Layer7
