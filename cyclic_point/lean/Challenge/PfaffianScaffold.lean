/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.PfaffianDefs

noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]
theorem pf_zero (A : Matrix (Fin 0) (Fin 0) R) : pf (m := 0) A = 1 := by sorry
theorem pf_two (A : Matrix (Fin 2) (Fin 2) R) : pf (m := 1) A = A 0 1 := by sorry
theorem pf_expand {m : ℕ} (A : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) R) :
    pf A = ∑ j : Fin (2*m+1), (-1 : R)^j.val * A 0 (pfPartner j) *
      pf (A.submatrix (pfDelete j) (pfDelete j)) := by sorry
theorem pfDelete_strictMono {m : ℕ} (j : Fin (2*m+1)) : StrictMono (pfDelete j) := by sorry
theorem isAlt_submatrix {ι κ : Type*} (A : Matrix ι ι R) (hA : IsAlt A)
    (f : κ → ι) (hf : Function.Injective f) : IsAlt (A.submatrix f f) := by sorry
theorem isAlt_congr {ι κ : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hA : IsAlt A) (B : Matrix κ ι R) : IsAlt (B * A * B.transpose) := by sorry
theorem pf_submatrix_perm {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) (σ : Equiv.Perm (Fin (2*m))) :
    pf (A.submatrix σ σ) = (Equiv.Perm.sign σ : R) * pf A := by sorry
theorem pf_congr {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) (B : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf (B * A * B.transpose) = B.det * pf A := by sorry
theorem pf_rect {n m : ℕ} (X : Matrix (Fin (2*m)) (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) :
    pf (X * A * X.transpose) = ∑ I : TP.Subset n (2*m),
      (X.submatrix id (TP.index I)).det * pf (A.submatrix (TP.index I) (TP.index I)) := by sorry
theorem pf_sq {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) : pf A ^ 2 = A.det := by sorry
end PG.LinearAlgebra
