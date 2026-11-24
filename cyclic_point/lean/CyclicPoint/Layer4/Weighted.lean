/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer4.Sign
import PG.LinearAlgebra.Pfaffian.Algebra
noncomputable section
open scoped BigOperators
open PG.LinearAlgebra
namespace CyclicPoint.Layer4

lemma weightedSign_pf_restrict {n m : ℕ} (s : Fin n → ℝ)
    (f : Fin (2*m) → Fin n) (hf : StrictMono f) :
    pf ((weightedSign s).submatrix f f) = ∏ i, s (f i) := by
  have h : (weightedSign s).submatrix f f =
      Matrix.diagonal (s ∘ f) * signMatrix (2*m) * Matrix.diagonal (s ∘ f) := by
    rw [← signMatrix_submatrix f hf]
    ext a b
    simp [weightedSign, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [h, pf_diagonal, signMatrix_pf, mul_one]
  rfl

lemma coefficient_eq_prod {n k : ℕ} (s : Fin n → ℝ) (I : Bases n k) :
    coefficient s I = ∏ i, s (TP.index I i) := by
  unfold coefficient
  rw [← Finset.prod_coe_sort]
  exact (Fintype.prod_equiv (I.1.orderIsoOfFin I.2).toEquiv _ _ (fun _ => rfl)).symm

theorem weightedSign_pf_minor {n m : ℕ} (s : Fin n → ℝ) (I : Bases n (2*m)) :
    pf ((weightedSign s).submatrix (TP.index I) (TP.index I)) = coefficient s I := by
  rw [coefficient_eq_prod]
  exact weightedSign_pf_restrict s (TP.index I) (I.1.orderEmbOfFin I.2).strictMono

lemma starIndex_zero (m : ℕ) : starIndex m 0 = none := by
  change finSuccEquiv (2*m+1) 0 = none
  exact finSuccEquiv_zero

lemma starIndex_partner {m : ℕ} (j : Fin (2*m+1)) :
    starIndex m (pfPartner j) = some j := by
  change finSuccEquiv (2*m+1) j.succ = some j
  exact finSuccEquiv_succ j

lemma starIndex_delete {m : ℕ} (j : Fin (2*m+1)) (i : Fin (2*m)) :
    starIndex m (pfDelete j i) = some (j.succAbove i) := by
  rw [pfDelete_eq, starIndex_partner]

theorem starSign_pf {n m : ℕ} (s : Fin n → ℝ) (I : Bases n (2*m+1)) :
    pf ((border ((weightedSign s).submatrix (TP.index I) (TP.index I)) (s ∘ TP.index I)).submatrix
      (starIndex m) (starIndex m)) = coefficient s I := by
  rw [pf_expand, coefficient_eq_prod]
  have hd (j : Fin (2*m+1)) :
      (((border ((weightedSign s).submatrix (TP.index I) (TP.index I)) (s ∘ TP.index I)).submatrix
        (starIndex m) (starIndex m)).submatrix (pfDelete j) (pfDelete j)) =
      (weightedSign s).submatrix (TP.index I ∘ j.succAbove) (TP.index I ∘ j.succAbove) := by
    ext a b
    simp [Matrix.submatrix_apply, starIndex_delete, border]
  simp_rw [hd]
  have hp (j : Fin (2*m+1)) :
      pf ((weightedSign s).submatrix (TP.index I ∘ j.succAbove) (TP.index I ∘ j.succAbove)) =
        ∏ a, s (TP.index I (j.succAbove a)) :=
    weightedSign_pf_restrict s _ ((I.1.orderEmbOfFin I.2).strictMono.comp j.strictMono_succAbove)
  simp_rw [hp]
  simp only [Matrix.submatrix_apply, starIndex_zero, starIndex_partner, border, Function.comp_apply]
  simp_rw [mul_assoc, ← Fin.prod_univ_succAbove (fun i => s (TP.index I i))]
  rw [← Finset.sum_mul, Fin.sum_neg_one_pow]
  simp

end CyclicPoint.Layer4
