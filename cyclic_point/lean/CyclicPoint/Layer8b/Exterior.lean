/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {m : ℕ}

theorem allOnes_even_eq (n : ℕ) : allOnes n (2*m) = powerForm (signMatrix n) m := by
  funext I
  change 1 = pf ((signMatrix n).submatrix (TP.index I) (TP.index I))
  rw [Layer4.signMatrix_submatrix _ (Layer5.index_strictMono' I), Layer4.signMatrix_pf]

theorem allOnes_odd_eq (n : ℕ) :
    allOnes n (2*m+1) = wedgeOne (fun _ => (1 : ℝ)) (powerForm (signMatrix n) m) := by
  rw [← allOnes_even_eq]
  funext I
  simp only [allOnes, wedgeOne, mul_one]
  rw [Fin.sum_neg_one_pow]
  simp

end CyclicPoint.Layer8b
