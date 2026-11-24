/- SPDX-License-Identifier: Apache-2.0
Frozen target statements. Challenge placeholders are not proofs. -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem evenExistence {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin (2*m)) ℝ, IsTopEigenspace (gram (weightedSign s)) Q := by sorry
theorem evenPositivity {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n) (Q : Matrix (Fin n) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) : OneStrictSign Q := by sorry
theorem oddExistence {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m+1 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin (2*m)) ℝ, IsTopEigenspace (gram (compressed s)) Q := by sorry
theorem oddPositivity {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m+1 ≤ n) (Q : Matrix (Fin n) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram (compressed s)) Q) :
    columnsPerp s Q ∧ OneStrictSign (lineFrame s Q) := by sorry
theorem topEigenspace_unique {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q R : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (hR : IsTopEigenspace A R) : columnSpace Q = columnSpace R := by sorry
end CyclicPoint.Layer3
