/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem invariantPlucker {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (h : M * Q = Q * B) :
    (Layer1.compound M).mulVec (pluckerOf Q) = B.det • pluckerOf Q := by sorry
theorem evenPositivity_of_pairBasis {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hpair : PairBasis (weightedSign s) U σ) (hgap : StrictCutoff n m σ) :
    IsTopEigenspace (gram (weightedSign s)) (firstColumns U hn) ∧
    OneStrictSign (firstColumns U hn) := by sorry
theorem oddPositivity_of_pairBasis {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n-1) (V : Matrix (Fin n) (Fin (n-1)) ℝ) (σ : ℕ → ℝ)
    (hpair : OddPairBasis s V σ) (hgap : StrictCutoff (n-1) m σ) :
    IsTopEigenspace (gram (compressed s)) (firstColumns V hn) ∧
    columnsPerp s (firstColumns V hn) ∧ OneStrictSign (lineFrame s (firstColumns V hn)) := by sorry
end CyclicPoint.Layer3
