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
theorem top_value_congr (A A' : Matrix (Fin q) (Fin q) ℝ) (h : A.charpoly = A'.charpoly)
    (Q Q' : Matrix (Fin q) (Fin r) ℝ) (hQ : IsTopEigenspace A Q) (hQ' : IsTopEigenspace A' Q') :
    (Q.transpose * A * Q).det = (Q'.transpose * A' * Q').det := by sorry
theorem skew_top_value_congr (M M' : Matrix (Fin q) (Fin q) ℝ) (hM : M.transpose = -M) (hM' : M'.transpose = -M')
    (h : M.charpoly = M'.charpoly) (Q Q' : Matrix (Fin q) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) (hQ' : IsTopEigenspace (gram M') Q') :
    (Q.transpose * M * Q).det = (Q'.transpose * M' * Q').det := by sorry
theorem collision_multiset (D D' : OrderedBlocks n q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ X₀' : Matrix (Fin k) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by sorry
theorem rank_three_value (D : OrderedBlocks n q) (hq : 3 ≤ q) :
    ∃ X₀ : Matrix (Fin 3) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      0 < part X₀ ∧ (oddRootPoly (sizes D)).eval (part X₀ / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (sizes D)).eval t = 0 → t ≤ part X₀ / n := by sorry
theorem oddRootPoly_ones (hn : 3 ≤ n) :
    (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval (Layer6.cyclicValue 3 n / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval t = 0 → t ≤ Layer6.cyclicValue 3 n / n := by sorry
end CyclicPoint.AllRank
