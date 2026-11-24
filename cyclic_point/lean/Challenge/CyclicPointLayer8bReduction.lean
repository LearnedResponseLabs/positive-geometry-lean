/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}
/-- **Reduction to comass, identity:** `Part(X) · det(X Xᵀ) = Φ_k(X)²`, for every `X`. -/
theorem part_mul_gram {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    part X * (X * X.transpose).det = (formEval (allOnes n k) X)^2 := by
  sorry

/-- **Reduction to comass:** participation is at most the squared comass of Φ_k ... -/
theorem part_le_sq_comass {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) : part X ≤ c^2 := by
  sorry

/-- ... with equality exactly on the planes that attain it. -/
theorem part_eq_sq_comass_iff {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X = c^2 ↔ Attains (allOnes n k) c X := by
  sorry
end CyclicPoint.Layer8b
