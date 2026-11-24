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
theorem rankTwoPoly_roots (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (t : ℝ) :
    (rankTwoPoly (squaredWeights s)).eval t = 0 ↔
      0 < t ∧ ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (weightedSign s)).mulVec v = t • v := by sorry
theorem rankTwo_top (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (Q : Matrix (Fin q) (Fin 2) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) :
    0 < (Q.transpose * weightedSign s * Q).det ∧
      (rankTwoPoly (squaredWeights s)).eval (Q.transpose * weightedSign s * Q).det = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (squaredWeights s)).eval t = 0 → t ≤ (Q.transpose * weightedSign s * Q).det := by sorry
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
