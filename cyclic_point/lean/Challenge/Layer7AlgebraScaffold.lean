/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
variable {n q k : ℕ}
theorem signMatrix_det (q : ℕ) : (signMatrix q).det = if q % 2 = 0 then 1 else 0 := by sorry
theorem principal_minor (s : Fin q → ℝ) (J : Finset (Fin q)) :
    ((weightedSign s).submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).det =
      if J.card % 2 = 0 then ∏ a ∈ J, s a ^ 2 else 0 := by sorry
theorem charpoly_weightedSign (s : Fin q → ℝ) : (weightedSign s).charpoly = evenCharpoly (squaredWeights s) := by sorry
theorem charpoly_sizes (D : OrderedBlocks n q) : (weightedSign (blockWeights D)).charpoly = evenCharpoly (sizes D) := by sorry
theorem charpoly_rankTwo (s : Fin q → ℝ) : (weightedSign s).charpoly =
    Polynomial.C ((-1 : ℝ)^(q/2)) * Polynomial.X^(q % 2) * (rankTwoPoly (squaredWeights s)).comp (-Polynomial.X^2) := by sorry
theorem charpoly_gram (s : Fin q → ℝ) :
    (gram (weightedSign s)).charpoly = Polynomial.X^(q % 2) * (rankTwoPoly (squaredWeights s))^2 := by sorry
theorem rankTwoPoly_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) : rankTwoPoly (d ∘ σ) = rankTwoPoly d := by sorry
end CyclicPoint.Layer7
