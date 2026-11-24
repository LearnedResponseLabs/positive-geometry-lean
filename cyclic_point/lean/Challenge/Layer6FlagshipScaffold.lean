/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n k m : ℕ}
theorem flagship_bound (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) : part X ≤ cyclicValue k n := by sorry
theorem flagship_equality (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X = cyclicValue k n ↔ SamePlane X (karp k n) := by sorry
theorem karp_part (hk : 1 ≤ k) (hkn : k ≤ n) : part (karp k n) = cyclicValue k n := by sorry
theorem flagship (hk : 1 ≤ k) (hkn : k ≤ n) :
    PositiveMaximal (karp k n) ∧ part (karp k n) = cyclicValue k n ∧
    ∀ X : Matrix (Fin k) (Fin n) ℝ, PositiveMaximal X → part X ≤ cyclicValue k n ∧ (part X = cyclicValue k n ↔ SamePlane X (karp k n)) := by sorry
theorem cyclicValue_self (hn : 1 ≤ n) : cyclicValue n n = 1 := by sorry
end CyclicPoint.Layer6
