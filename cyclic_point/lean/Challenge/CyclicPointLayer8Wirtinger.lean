/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer8
variable {N r m : ℕ}
theorem powerForm_eval (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (Z : Matrix (Fin (2*m)) (Fin N) ℝ) :
    formEval (powerForm A m) Z = pf (Z * A * Z.transpose) := by sorry
theorem wirtinger_value (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (U : Matrix (Fin N) (Fin N) ℝ) (σ : ℕ → ℝ) (hU : SkewNormalForm A U σ) (hm : 2*m ≤ N) :
    IsComass (powerForm A m) (∏ a ∈ Finset.range m, σ a) ∧
      Attains (powerForm A m) (∏ a ∈ Finset.range m, σ a) (firstColumns U hm).transpose := by sorry
theorem wirtinger_rigid (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (U : Matrix (Fin N) (Fin N) ℝ) (σ : ℕ → ℝ) (hU : SkewNormalForm A U σ)
    (hm1 : 1 ≤ m) (hm : 2*m ≤ N) (hgap : (if m < N / 2 then σ m else 0) < σ (m-1))
    (Z : Matrix (Fin (2*m)) (Fin N) ℝ) :
    Attains (powerForm A m) (∏ a ∈ Finset.range m, σ a) Z ↔ SamePlane Z (firstColumns U hm).transpose := by sorry
end CyclicPoint.Layer8
