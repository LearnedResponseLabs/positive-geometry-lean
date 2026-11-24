/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q k m r : ℕ}
theorem top_value_congr (A A' : Matrix (Fin q) (Fin q) ℝ) (h : A.charpoly = A'.charpoly)
    (Q Q' : Matrix (Fin q) (Fin r) ℝ) (hQ : IsTopEigenspace A Q) (hQ' : IsTopEigenspace A' Q') :
    (Q.transpose * A * Q).det = (Q'.transpose * A' * Q').det := by sorry
theorem skew_top_value_congr (M M' : Matrix (Fin q) (Fin q) ℝ) (hM : M.transpose = -M) (hM' : M'.transpose = -M')
    (h : M.charpoly = M'.charpoly) (Q Q' : Matrix (Fin q) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) (hQ' : IsTopEigenspace (gram M') Q') :
    (Q.transpose * M * Q).det = (Q'.transpose * M' * Q').det := by sorry
end CyclicPoint.AllRank
