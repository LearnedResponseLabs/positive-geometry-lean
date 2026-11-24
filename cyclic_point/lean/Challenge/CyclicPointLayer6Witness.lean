/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n k m : ℕ}
theorem karp_minor (hk : 1 ≤ k) (hkn : k ≤ n) (I : Bases n k) : plucker (karp k n) I = karpMinorValue n k I := by sorry
theorem karp_positive (hk : 1 ≤ k) (hkn : k ≤ n) : PositiveMaximal (karp k n) := by sorry
theorem karp_twistedShift (hk : 1 ≤ k) (hkn : k ≤ n) : ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det = 1 ∧ twistedShift (karp k n) = R * karp k n := by sorry
end CyclicPoint.Layer6
