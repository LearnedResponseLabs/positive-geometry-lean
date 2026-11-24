/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer8
variable {N r m : ℕ}
theorem skewNormalForm_exists (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A) :
    ∃ U σ, SkewNormalForm A U σ := by sorry
end CyclicPoint.Layer8
