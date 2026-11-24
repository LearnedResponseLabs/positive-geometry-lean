/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {q k m : ℕ}
theorem samePlane_iff_rowChange (Z W : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W) :
    SamePlane Z W ↔ ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det ≠ 0 ∧ Z = R * W := by sorry
theorem samePlane_of_plucker (Z W : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W)
    (c : ℝ) (hc : c ≠ 0) (h : ∀ I, plucker Z I = c * plucker W I) : SamePlane Z W := by sorry
theorem bordered_cauchyBinet (M : Matrix (Fin q) (Fin q) ℝ) (g : Fin q → ℝ)
    (Z : Matrix (Fin (k+1)) (Fin q) ℝ) :
    (border (Z * M * Z.transpose) (Z.mulVec g)).det =
      ∑ I, ∑ J, plucker Z I * Layer1.contracted M g I J * plucker Z J := by sorry
theorem weighted_even (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hm : 1 ≤ m) (hq : 2*m ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (weightedSign s)) Q)
    (Z : Matrix (Fin (2*m)) (Fin q) ℝ) (hZ : FullRowRank Z) :
    weightedPart s Z ≤ (Q.transpose * weightedSign s * Q).det ∧
    (weightedPart s Z = (Q.transpose * weightedSign s * Q).det ↔ SamePlane Z Q.transpose) := by sorry
theorem weighted_odd (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hm : 1 ≤ m) (hq : 2*m+1 ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q)
    (Z : Matrix (Fin (2*m+1)) (Fin q) ℝ) (hZ : FullRowRank Z) :
    weightedPart s Z ≤ Layer1.normSq s * (Q.transpose * compressed s * Q).det ∧
    (weightedPart s Z = Layer1.normSq s * (Q.transpose * compressed s * Q).det ↔
      SamePlane Z (lineFrame s Q).transpose) := by sorry
end CyclicPoint.Layer5
