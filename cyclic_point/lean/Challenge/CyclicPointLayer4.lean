/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer4.Defs
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer4
theorem signMatrix_pf (m : ℕ) : pf (signMatrix (2*m)) = 1 := by sorry
theorem weightedSign_pf_minor {n m : ℕ} (s : Fin n → ℝ) (I : Bases n (2*m)) :
    pf ((weightedSign s).submatrix (TP.index I) (TP.index I)) = coefficient s I := by sorry
theorem starSign_pf {n m : ℕ} (s : Fin n → ℝ) (I : Bases n (2*m+1)) :
    pf ((border ((weightedSign s).submatrix (TP.index I) (TP.index I)) (s ∘ TP.index I)).submatrix
      (starIndex m) (starIndex m)) = coefficient s I := by sorry
theorem even_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m), coefficient s I * plucker X I)^2 =
      (X * weightedSign s * X.transpose).det := by sorry
theorem odd_numerator {n m : ℕ} (s : Fin n → ℝ) (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m+1), coefficient s I * plucker X I)^2 =
      (border (X * weightedSign s * X.transpose) (X.mulVec s)).det := by sorry
theorem even_numerator_quadratic {n m : ℕ} (s : Fin n → ℝ)
    (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (∑ I : Bases n (2*m), coefficient s I * plucker X I)^2 =
      ∑ I : Bases n (2*m), ∑ J : Bases n (2*m),
        plucker X I * Layer1.compound (weightedSign s) I J * plucker X J := by sorry
theorem total_eq_sum_plucker {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    PG.total (bases n k) (TP.maxMinor X) = ∑ I : Bases n k, plucker X I := by sorry
theorem even_numerator_unweighted {n m : ℕ} (X : Matrix (Fin (2*m)) (Fin n) ℝ) :
    (PG.total (bases n (2*m)) (TP.maxMinor X))^2 =
      (X * signMatrix n * X.transpose).det := by sorry
theorem odd_numerator_unweighted {n m : ℕ} (X : Matrix (Fin (2*m+1)) (Fin n) ℝ) :
    (PG.total (bases n (2*m+1)) (TP.maxMinor X))^2 =
      (border (X * signMatrix n * X.transpose) (X.mulVec (fun _ => 1))).det := by sorry
end CyclicPoint.Layer4
