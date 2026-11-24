/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Basic
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R S : Type*} [CommRing R] [CommRing S]

lemma pfDelete_eq {m : ℕ} (j : Fin (2*m+1)) (i : Fin (2*m)) :
    pfDelete j i = pfPartner (j.succAbove i) := by
  apply Fin.ext
  simp only [pfDelete, pfPartner, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

lemma prod_pfDelete {m : ℕ} (s : Fin (2*(m+1)) → R) (j : Fin (2*m+1)) :
    (∏ i, s i) = s 0 * s (pfPartner j) * ∏ i, s (pfDelete j i) := by
  let e : Fin ((2*m+1)+1) ≃ Fin (2*(m+1)) := finCongr (by omega)
  have hp : (∏ i, s i) = ∏ i, s (e i) :=
    (Fintype.prod_equiv e (fun i => s (e i)) s (fun _ => rfl)).symm
  rw [hp, Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j]
  simp only [pfDelete_eq]
  exact (mul_assoc _ _ _).symm

theorem pf_diagonal {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (s : Fin (2*m) → R) :
    pf (Matrix.diagonal s * A * Matrix.diagonal s) = (∏ i, s i) * pf A := by
  induction m with
  | zero => simp [pf]
  | succ m ih =>
    rw [pf_expand, pf_expand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd : (Matrix.diagonal s * A * Matrix.diagonal s).submatrix (pfDelete j) (pfDelete j) =
        Matrix.diagonal (s ∘ pfDelete j) * A.submatrix (pfDelete j) (pfDelete j) *
          Matrix.diagonal (s ∘ pfDelete j) := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hd, ih, prod_pfDelete s j]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
    ring

theorem pf_map {m : ℕ} (f : R →+* S) (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf (A.map f) = f (pf A) := by
  induction m with
  | zero => simp [pf]
  | succ m ih =>
    rw [pf_expand, pf_expand, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h : (A.map f).submatrix (pfDelete j) (pfDelete j) =
        (A.submatrix (pfDelete j) (pfDelete j)).map f := rfl
    rw [h, ih]
    simp

theorem pf_sq_two (A : Matrix (Fin 2) (Fin 2) R) (hA : IsAlt A) :
    pf (m := 1) A ^ 2 = A.det := by
  rw [pf_two, Matrix.det_fin_two, hA.2 0, hA.2 1, alt_entry hA 0 1]
  ring

end PG.LinearAlgebra
