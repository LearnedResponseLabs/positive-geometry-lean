/- SPDX-License-Identifier: Apache-2.0
   The general lift calculation extends an earlier Apache-2.0 proof.
   Statements are frozen in Challenge/OG.lean, layer_0. -/
import OG.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.Eval

set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG
variable {R : Type*} [CommRing R]

theorem lift_eta_lift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    lift A * eta N * (lift A)ᵀ = (2 : R) • (A + Aᵀ) := by
  ext r s
  have key : ∀ x : Fin N,
      ((if r = x then (1 : R) else 0) + A r x) * 1 * ((if s = x then 1 else 0) + A s x) +
        ((if r = x then 1 else 0) - A r x) * (-1) * ((if s = x then 1 else 0) - A s x) =
      2 * ((if r = x then A s x else 0) + (if s = x then A r x else 0)) := by
    intro x; split_ifs <;> ring
  rw [Matrix.mul_apply]
  simp only [eta, Matrix.mul_diagonal, Matrix.transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, lift, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Fin.val_zero, Fin.val_one, if_true, show (1 : ℕ) = 0 ↔ False from by decide, if_false]
  simp only [key, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

theorem lift_isotropic {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (hA : Aᵀ = -A) :
    lift A * eta N * (lift A)ᵀ = (0 : Matrix (Fin N) (Fin N) R) := by
  rw [lift_eta_lift, hA, add_neg_cancel, smul_zero]

theorem plucker_eq_maxMinor {N : ℕ} (M : Matrix (Fin N) (Col N) R)
    (I : Finset (Fin (2*N))) :
    plucker M I = TP.maxMinor (M.submatrix id (colEquiv N).symm) I := by
  rfl

theorem eval_Z {K : Type*} [CommRing K] {N : ℕ} (G : BGraph N)
    (T : Finset (Fin G.vertexCount)) (t : Fin G.edgeCount → K) :
    MvPolynomial.eval₂ (Int.castRingHom K) t (Z G T) = ZValue G T t := by
  simp [Z, ZValue]

private theorem facet_two_zero (a : R) : facet (skewTwo a) ⟨0, by decide⟩ = 2*a := by
  let I : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  have hI : cycInterval 2 0 2 = I := by decide
  have hc : I.card = 2 := by decide
  have h0 : (I.orderIsoOfFin hc (⟨0, by decide⟩ : Fin 2)).val = (⟨0, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  have h1 : (I.orderIsoOfFin hc (⟨1, by decide⟩ : Fin 2)).val = (⟨1, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  unfold facet plucker
  rw [hI, dif_pos hc, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  erw [h0, h1]
  norm_num [lift, skewTwo, colEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring

private theorem facet_two_one (a : R) : facet (skewTwo a) ⟨1, by decide⟩ = 1-a^2 := by
  let I : Finset (Fin 4) := {⟨1, by decide⟩, ⟨2, by decide⟩}
  have hI : cycInterval 2 1 2 = I := by decide
  have hc : I.card = 2 := by decide
  have h0 : (I.orderIsoOfFin hc (⟨0, by decide⟩ : Fin 2)).val = (⟨1, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  have h1 : (I.orderIsoOfFin hc (⟨1, by decide⟩ : Fin 2)).val = (⟨2, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  unfold facet plucker
  rw [hI, dif_pos hc, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  erw [h0, h1]
  norm_num [lift, skewTwo, colEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring

theorem facets_two {K : Type*} [Field K] [CharZero K] (a : K) :
    facet (skewTwo a) ⟨0, by decide⟩ = 2*a ∧
    facet (skewTwo a) ⟨1, by decide⟩ = 1-a^2 ∧
    facet (skewTwo a) ⟨1, by decide⟩ + (a/2)*facet (skewTwo a) ⟨0, by decide⟩ = 1 := by
  rw [facet_two_zero, facet_two_one]
  refine ⟨rfl,rfl,?_⟩
  field_simp
  ring

end OG
#print axioms OG.lift_eta_lift
#print axioms OG.lift_isotropic
#print axioms OG.facets_two
#print axioms OG.plucker_eq_maxMinor
#print axioms OG.eval_Z
