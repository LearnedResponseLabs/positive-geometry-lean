/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer6
namespace CyclicPoint.Layer9
variable {n k : ℕ}
theorem zero_minor_strict (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (I₀ : Bases n k) (h₀ : plucker X I₀ = 0) :
    part X < cyclicValue k n := by sorry
theorem nonneg_bound_equality (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (hnn : ∀ I : Bases n k, 0 ≤ plucker X I) :
    part X ≤ cyclicValue k n ∧
      (part X = cyclicValue k n ↔ SamePlane X (karp k n)) ∧
      (part X = cyclicValue k n → PositiveMaximal X) := by sorry
theorem nonneg_boundary_strict (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (hnn : ∀ I : Bases n k, 0 ≤ plucker X I) (hb : ¬ PositiveMaximal X) :
    part X < cyclicValue k n := by sorry
end CyclicPoint.Layer9
