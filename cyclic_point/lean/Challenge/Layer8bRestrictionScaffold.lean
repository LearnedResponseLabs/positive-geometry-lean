/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}
/-- **Restriction, evaluation:** the restricted form evaluates as the form on the image plane (any `S`). -/
theorem pullback_eval {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (Y : Matrix (Fin k) (Fin d) ℝ) :
    formEval (pullback α S) Y = formEval α (Y * S.transpose) := by
  sorry

/-- **Restriction replaces Θ by Θ|_V:** the restricted power form is the power form of `Sᵀ A S`. -/
theorem pullback_powerForm (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (S : Matrix (Fin N) (Fin d) ℝ) :
    pullback (powerForm A m) S = powerForm (S.transpose * A * S) m := by
  sorry

/-- **Restriction preserves equality:** for an orthonormal frame `S`, a plane attains the restricted form's
value exactly when its image attains the form's. -/
theorem pullback_attains {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (c : ℝ) (Y : Matrix (Fin k) (Fin d) ℝ) :
    Attains (pullback α S) c Y ↔ Attains α c (Y * S.transpose) := by
  sorry
end CyclicPoint.Layer8b
