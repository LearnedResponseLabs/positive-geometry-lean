/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n k m : ℕ}
theorem even_value (hm : 1 ≤ m) (h : 2*m ≤ n) :
    ((firstColumns (evenFourier n) h).transpose * weightedSign (ones n) * firstColumns (evenFourier n) h).det = cyclicValue (2*m) n := by sorry
theorem odd_value (hm : 1 ≤ m) (h : 2*m ≤ n-1) :
    (n : ℝ) * ((firstColumns (oddFourier n) h).transpose * compressed (ones n) * firstColumns (oddFourier n) h).det = cyclicValue (2*m+1) n := by sorry
theorem karp_even_frame (h : 2*m ≤ n) : (firstColumns (evenFourier n) h).transpose = Real.sqrt (2 / n) • karp (2*m) n := by sorry
theorem karp_odd_frame (h : 2*m ≤ n-1) : (lineFrame (ones n) (firstColumns (oddFourier n) h)).transpose =
    Matrix.diagonal (fun a : Fin (2*m+1) => if a.val = 0 then 1 / Real.sqrt n else Real.sqrt (2 / n)) * karp (2*m+1) n := by sorry
end CyclicPoint.Layer6
