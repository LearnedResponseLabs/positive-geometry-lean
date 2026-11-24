/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
variable {n q k : ℕ}
theorem rankTwoPoly_roots (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (t : ℝ) :
    (rankTwoPoly (squaredWeights s)).eval t = 0 ↔
      0 < t ∧ ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (weightedSign s)).mulVec v = t • v := by sorry
theorem rankTwo_top (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (Q : Matrix (Fin q) (Fin 2) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) :
    0 < (Q.transpose * weightedSign s * Q).det ∧
      (rankTwoPoly (squaredWeights s)).eval (Q.transpose * weightedSign s * Q).det = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (squaredWeights s)).eval t = 0 → t ≤ (Q.transpose * weightedSign s * Q).det := by sorry
end CyclicPoint.Layer7
