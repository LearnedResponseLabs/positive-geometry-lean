/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q k m r : ℕ}
theorem rankTwoPoly_cos (d : Fin q → ℝ) (x : ℝ) (hx : 0 < x) :
    x^(q % 2) * (rankTwoPoly d).eval (x^2) = (∏ b, Real.sqrt (x^2 + d b ^ 2)) * Real.cos (theta d x) := by sorry
theorem oddRootPoly_sin (d : Fin q → ℝ) (hd : ∀ b, 0 < d b) (x : ℝ) (hx : 0 < x) :
    x^((q+1) % 2) * esymm d 1 * (oddRootPoly d).eval (x^2) = (∏ b, Real.sqrt (x^2 + d b ^ 2)) * Real.sin (theta d x) := by sorry
theorem collision_value_arctan (D : OrderedBlocks n q) (hk : 2 ≤ k) (hkq : k ≤ q) :
    ∃ X₀ : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      ∃ x : Fin (k/2) → ℝ, (∀ a, 0 < x a ∧ theta (sizes D) (x a) = (2 * (a : ℝ) + 1 + ((k % 2 : ℕ) : ℝ)) * Real.pi / 2) ∧
        part X₀ = (if k % 2 = 1 then (n : ℝ) else 1) * ∏ a, x a ^ 2 := by sorry
end CyclicPoint.AllRank
