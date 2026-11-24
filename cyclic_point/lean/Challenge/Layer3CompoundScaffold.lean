/- SPDX-License-Identifier: Apache-2.0
Compound functoriality needed by the pending pair-basis spectral bound. -/
import CyclicPoint.Layer3.Defs
noncomputable section
namespace CyclicPoint.Layer3
theorem compound_mul {n r : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Layer1.compound (r:=r) (A*B) = Layer1.compound A * Layer1.compound B := by sorry
theorem compound_transpose {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Layer1.compound (r:=r) A.transpose = (Layer1.compound A).transpose := by sorry
theorem compound_one (n r : ℕ) :
    Layer1.compound (r:=r) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by sorry
theorem compound_orthogonal {n r : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) :
    (Layer1.compound (r:=r) U).transpose * Layer1.compound U = 1 := by sorry
end CyclicPoint.Layer3
