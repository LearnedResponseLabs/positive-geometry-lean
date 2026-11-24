/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n k m : ℕ}
theorem flagship (hk : 1 ≤ k) (hkn : k ≤ n) :
    PositiveMaximal (karp k n) ∧ part (karp k n) = cyclicValue k n ∧
    ∀ X : Matrix (Fin k) (Fin n) ℝ, PositiveMaximal X → part X ≤ cyclicValue k n ∧ (part X = cyclicValue k n ↔ SamePlane X (karp k n)) := by sorry
end CyclicPoint.Layer6
