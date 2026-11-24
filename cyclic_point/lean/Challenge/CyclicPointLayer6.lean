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
theorem even_value (hm : 1 ≤ m) (h : 2*m ≤ n) :
    ((firstColumns (evenFourier n) h).transpose * weightedSign (ones n) * firstColumns (evenFourier n) h).det = cyclicValue (2*m) n := by sorry
theorem odd_value (hm : 1 ≤ m) (h : 2*m ≤ n-1) :
    (n : ℝ) * ((firstColumns (oddFourier n) h).transpose * compressed (ones n) * firstColumns (oddFourier n) h).det = cyclicValue (2*m+1) n := by sorry
theorem karp_even_frame (h : 2*m ≤ n) : (firstColumns (evenFourier n) h).transpose = Real.sqrt (2 / n) • karp (2*m) n := by sorry
theorem karp_odd_frame (h : 2*m ≤ n-1) : (lineFrame (ones n) (firstColumns (oddFourier n) h)).transpose =
    Matrix.diagonal (fun a : Fin (2*m+1) => if a.val = 0 then 1 / Real.sqrt n else Real.sqrt (2 / n)) * karp (2*m+1) n := by sorry
theorem karp_minor (hk : 1 ≤ k) (hkn : k ≤ n) (I : Bases n k) : plucker (karp k n) I = karpMinorValue n k I := by sorry
theorem karp_positive (hk : 1 ≤ k) (hkn : k ≤ n) : PositiveMaximal (karp k n) := by sorry
theorem karp_twistedShift (hk : 1 ≤ k) (hkn : k ≤ n) : ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det = 1 ∧ twistedShift (karp k n) = R * karp k n := by sorry
theorem flagship_bound (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) : part X ≤ cyclicValue k n := by sorry
theorem flagship_equality (hk : 1 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X = cyclicValue k n ↔ SamePlane X (karp k n) := by sorry
theorem karp_part (hk : 1 ≤ k) (hkn : k ≤ n) : part (karp k n) = cyclicValue k n := by sorry
theorem flagship (hk : 1 ≤ k) (hkn : k ≤ n) :
    PositiveMaximal (karp k n) ∧ part (karp k n) = cyclicValue k n ∧
    ∀ X : Matrix (Fin k) (Fin n) ℝ, PositiveMaximal X → part X ≤ cyclicValue k n ∧ (part X = cyclicValue k n ↔ SamePlane X (karp k n)) := by sorry
theorem cyclicValue_self (hn : 1 ≤ n) : cyclicValue n n = 1 := by sorry
end CyclicPoint.Layer6
