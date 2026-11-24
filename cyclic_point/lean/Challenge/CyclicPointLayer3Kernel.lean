/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem projection_kills {n : ℕ} (g : Fin n → ℝ) :
    (Layer1.projection g).mulVec g = 0 := by sorry
theorem compressed_kills {n : ℕ} (s : Fin n → ℝ) :
    (compressed s).mulVec s = 0 := by sorry
theorem topGram_kernel_perp {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram M) Q)
    (hrn : r < n) (g : Fin n → ℝ) (hg : M.mulVec g = 0) :
    columnsPerp g Q := by sorry
theorem oddColumnsPerp {n r : ℕ} (s : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q)
    (hrn : r < n) : columnsPerp s Q := by sorry
end CyclicPoint.Layer3
