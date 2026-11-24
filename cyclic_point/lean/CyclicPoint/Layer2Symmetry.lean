/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Layer2.KernelDefs
import CyclicPoint.Layer1.Coordinates
noncomputable section
namespace CyclicPoint.Layer2
variable {n k : ℕ}
theorem oddContractedSymmetric (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (hk : Even k) (g : Fin n → ℝ) :
    (Layer1.contracted (k:=k) M g).IsSymm := by
  have hC : (Layer1.compound (r:=k) M).transpose = Layer1.compound M := by
    ext I J
    exact Layer1.evenSymmetric M hM hk J I
  rw [← Layer1.contractionCoordinates]
  simp [Matrix.IsSymm, Layer1.epsilon, Matrix.transpose_mul, hC, Matrix.mul_assoc]

end CyclicPoint.Layer2
