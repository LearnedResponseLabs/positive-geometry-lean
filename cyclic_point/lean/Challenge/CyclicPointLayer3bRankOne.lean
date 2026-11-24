/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem det_rankOne_update {r : ℕ} (B : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (v u : Fin (r+1) → ℝ) :
    (B + Matrix.vecMulVec v u).det = B.det + Layer1.cofactor B v u := by sorry
theorem compound_rankOne_update {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (c : ℝ) :
    Layer1.compound (r:=k+1) (M + c • Matrix.vecMulVec g g) =
      Layer1.compound M + c • Layer1.contracted (k:=k) M g := by sorry
end CyclicPoint.Layer3
