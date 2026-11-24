/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem compound_gram_top_bound {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram M) Q)
    (x : Bases n r → ℝ) :
    dotProduct x ((Layer1.compound (gram M)).mulVec x) ≤
      (Q.transpose * gram M * Q).det * dotProduct x x := by sorry
end CyclicPoint.Layer3
