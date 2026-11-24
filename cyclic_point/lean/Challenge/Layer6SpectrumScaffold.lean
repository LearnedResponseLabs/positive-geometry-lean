/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6
variable {n k m : ℕ}
theorem evenFourier_orthonormal (n : ℕ) : Orthonormal (evenFourier n) := by sorry
theorem evenFourier_eigen (n : ℕ) : weightedSign (ones n) * evenFourier n = evenFourier n * pairBlock n (evenPairs n) := by sorry
theorem oddFourier_frame (n : ℕ) (hn : 1 ≤ n) : Orthonormal (lineFrame (ones n) (oddFourier n)) ∧ columnsPerp (ones n) (oddFourier n) := by sorry
theorem oddFourier_eigen (n : ℕ) : compressed (ones n) * oddFourier n = oddFourier n * pairBlock (n-1) (oddPairs n) := by sorry
theorem evenPairs_order (n : ℕ) : (∀ a, a < n / 2 → 0 < evenPairs n a) ∧ ∀ a b, a < b → b < n / 2 → evenPairs n b < evenPairs n a := by sorry
theorem oddPairs_order (n : ℕ) : (∀ a, a < (n-1) / 2 → 0 < oddPairs n a) ∧ ∀ a b, a < b → b < (n-1) / 2 → oddPairs n b < oddPairs n a := by sorry
theorem evenFourier_top (hm : 1 ≤ m) (h : 2*m ≤ n) : IsTopEigenspace (gram (weightedSign (ones n))) (firstColumns (evenFourier n) h) := by sorry
theorem oddFourier_top (hm : 1 ≤ m) (h : 2*m ≤ n-1) : IsTopEigenspace (gram (compressed (ones n))) (firstColumns (oddFourier n) h) := by sorry
end CyclicPoint.Layer6
