/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer8
variable {N r m : ℕ}
theorem skewNormalForm_exists (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A) :
    ∃ U σ, SkewNormalForm A U σ := by sorry
theorem compression_interlacing (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (Q : Matrix (Fin N) (Fin r) ℂ) (hQ : Qᴴ * Q = 1) (hK : (Qᴴ * H * Q).IsHermitian)
    (j : ℕ) (hj : j < r) : topEig hK j ≤ topEig hH j := by sorry
theorem interlacing_equality (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (Q : Matrix (Fin N) (Fin r) ℂ) (hQ : Qᴴ * Q = 1) (hK : (Qᴴ * H * Q).IsHermitian)
    (hm : m ≤ r) (heq : ∀ j, j < m → topEig hK j = topEig hH j) :
    ∃ Ψ : Matrix (Fin r) (Fin m) ℂ, Ψᴴ * Ψ = 1 ∧
      H * (Q * Ψ) = (Q * Ψ) * Matrix.diagonal (fun j : Fin m => (topEig hH j.val : ℂ)) := by sorry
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
