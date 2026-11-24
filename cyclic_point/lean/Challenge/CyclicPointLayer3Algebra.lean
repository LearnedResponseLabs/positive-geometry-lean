/- SPDX-License-Identifier: Apache-2.0
Additional algebra checkpoint, explicitly separate from the pair-basis targets. -/
import CyclicPoint.Layer3.Defs
import PG.LinearAlgebra.Layer2.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3
theorem cauchyBinet_bases {n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    (A * B).det = ∑ I : Bases n r,
      (A.submatrix id (TP.index I)).det * (B.submatrix (TP.index I) id).det := by sorry
theorem plucker_mul {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) :
    pluckerOf (M * Q) = (Layer1.compound M).mulVec (pluckerOf Q) := by sorry
theorem gramPlucker {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) :
    (Q.transpose * Q).det = ∑ I : Bases n r, (pluckerOf Q I)^2 := by sorry
theorem plucker_ne_zero {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) : pluckerOf Q ≠ 0 := by sorry
theorem columnChange {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    pluckerOf (Q * B) = B.det • pluckerOf Q := by sorry
theorem evenPositivity_of_topCompound {n r : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hr : Even r) (hr0 : 0 < r) (hrn : r < n)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q)
    (B : Matrix (Fin r) (Fin r) ℝ) (hInv : weightedSign s * Q = Q * B)
    (hTop : PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) (weightedSign s)) B.det) :
    OneStrictSign Q := by sorry
theorem oddPositivity_of_topContracted {n k : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hk : Even k) (hkn : k+1 < n)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Orthonormal (lineFrame s Q))
    (L : ℝ) (hTop : PG.LinearAlgebra.RayleighMaximum
      (Layer1.contracted (k:=k) (weightedSign s) s) L)
    (hEigen : PG.LinearAlgebra.Eigen (Layer1.contracted (weightedSign s) s) L
      (pluckerOf (lineFrame s Q))) : OneStrictSign (lineFrame s Q) := by sorry
end CyclicPoint.Layer3
