/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q k m r : ℕ}
theorem charpoly_compressed_pos (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) :
    (compressed s).charpoly = oddCharpoly (squaredWeights s) := by sorry
theorem charpoly_gram_compressed (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) :
    (gram (compressed s)).charpoly = Polynomial.X^(2 - q % 2) * (oddRootPoly (squaredWeights s))^2 := by sorry
theorem oddRootPoly_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) : oddRootPoly (d ∘ σ) = oddRootPoly d := by sorry
end CyclicPoint.AllRank
