/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementDeterminant
import OG.GenericSkewEval
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.L1

theorem orderEmb_sum_ring {R : Type*} [CommRing R] {m n : ℕ}
    (I : Finset (Fin m)) (hI : I.card = n) (f : Fin m → R) :
    (∑ j : Fin n, f (I.orderEmbOfFin hI j)) = ∑ a ∈ I, f a := by
  rw [← Finset.sum_attach I f]
  exact Fintype.sum_equiv (I.orderIsoOfFin hI).toEquiv _ _ (fun _ => rfl)

theorem selected_mul {R : Type*} [CommRing R] {N : ℕ}
    (U : Matrix (Fin N) (Fin (2*N)) R) (H : Matrix (Fin (2*N)) (Fin N) R)
    (I : Finset (Fin (2*N))) (hI : I.card = N) (hC : Iᶜ.card = N) :
    U.submatrix id (I.orderEmbOfFin hI) * H.submatrix (I.orderEmbOfFin hI) id +
    U.submatrix id (Iᶜ.orderEmbOfFin hC) * H.submatrix (Iᶜ.orderEmbOfFin hC) id = U * H := by
  ext r s
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
  rw [orderEmb_sum_ring I hI (fun a => U r a * H a s),
    orderEmb_sum_ring Iᶜ hC (fun a => U r a * H a s)]
  exact Finset.sum_add_sum_compl I _

theorem column_sign_parity {R : Type*} [CommRing R] {N : ℕ} (c : Fin (2*N)) :
    (if ((colEquiv N).symm c).2.val = 0 then (1 : R) else -1) = (-1)^c.val := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (colEquiv N).surjective c
  rw [Equiv.symm_apply_apply]
  have hv : (colEquiv N (j,b)).val = j.val*2+b.val := by
    simp [colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [hv]
  have heven : (-1 : R)^(j.val*2) = 1 := by rw [Nat.mul_comm,pow_mul]; norm_num
  rw [pow_add,heven,one_mul]
  fin_cases b <;> norm_num

theorem selected_co_det {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (J : Finset (Fin (2*N))) (hJ : J.card = N) :
    ((coLinear A).submatrix (J.orderEmbOfFin hJ) id).det =
      (∏ a ∈ J, (-1 : R)^a.val) * plucker (lift A) J := by
  have he : (coLinear A).submatrix (J.orderEmbOfFin hJ) id =
      Matrix.diagonal (fun j => (-1 : R)^(J.orderEmbOfFin hJ j).val) *
        ((linearLift A).submatrix id (J.orderEmbOfFin hJ))ᵀ := by
    ext i j
    simp only [coLinear,linearLift,eta,Matrix.submatrix_apply,Matrix.diagonal_mul,Matrix.transpose_apply,id_eq,
      column_sign_parity]
  rw [he,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose]
  have hp : (∏ j : Fin N, (-1 : R)^(J.orderEmbOfFin hJ j).val) = ∏ a ∈ J, (-1 : R)^a.val := by
    rw [← Finset.prod_attach J (fun a => (-1 : R)^a.val)]
    exact Fintype.prod_equiv (J.orderIsoOfFin hJ).toEquiv _ _ (fun _ => rfl)
  rw [hp]
  congr 1
  unfold plucker
  rw [dif_pos hJ]
  rfl

theorem selected_lift_det {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (J : Finset (Fin (2*N))) (hJ : J.card = N) :
    ((linearLift A).submatrix id (J.orderEmbOfFin hJ)).det = plucker (lift A) J := by
  unfold plucker
  rw [dif_pos hJ]
  rfl

theorem plucker_compl_domain {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (hA : IsSkew A) (I : TP.Subset (2*N) N) :
    plucker (lift A) I.val = plucker (lift A) I.valᶜ := by
  have hC : I.valᶜ.card = N := by simp [Finset.card_compl,I.property]; omega
  let f := I.val.orderEmbOfFin I.property
  let g := I.valᶜ.orderEmbOfFin hC
  have hz := selected_mul (linearLift A) (coLinear A) I.val I.property hC
  rw [linear_coLinear_zero A hA.1] at hz
  have ht := selected_mul (dualLinear N (R := R)) (coLinear A) I.val I.property hC
  rw [dual_coLinear A] at ht
  have hh := scaled_block_complement ((linearLift A).submatrix id f) ((linearLift A).submatrix id g)
    ((dualLinear N).submatrix id f) ((dualLinear N).submatrix id g)
    ((coLinear A).submatrix f id) ((coLinear A).submatrix g id) (2 : R) hz ht
  dsimp only [f,g] at hh
  rw [augmented_lift_det A I.val I.property hC,selected_co_det A I.valᶜ hC,
    selected_lift_det A I.val I.property,Fintype.card_fin] at hh
  have hp : (∏ a ∈ I.val, (-1 : R)^a.val) * (∏ a ∈ I.valᶜ, (-1 : R)^a.val) = (-1)^N := by
    rw [Finset.prod_mul_prod_compl]
    simpa only [Int.cast_prod,Int.cast_pow,Int.cast_neg,Int.cast_one] using
      congrArg (Int.cast : ℤ → R) (parity_prod_univ N)
  have hsign : (-2 : R)^N * (-1)^N = 2^N := by
    rw [← mul_pow]
    congr 1
    ring
  have hscaled : (2 : R)^N * plucker (lift A) I.valᶜ = (2 : R)^N * plucker (lift A) I.val := by
    calc
      _ = ((∏ a ∈ I.val, (-1 : R)^a.val) * (-2)^N) *
          ((∏ a ∈ I.valᶜ, (-1 : R)^a.val) * plucker (lift A) I.valᶜ) := by
        rw [show ((∏ a ∈ I.val, (-1 : R)^a.val) * (-2)^N) *
            ((∏ a ∈ I.valᶜ, (-1 : R)^a.val) * plucker (lift A) I.valᶜ) =
            ((-2)^N * ((∏ a ∈ I.val, (-1 : R)^a.val) * (∏ a ∈ I.valᶜ, (-1 : R)^a.val))) *
              plucker (lift A) I.valᶜ by ring,hp,hsign]
      _ = _ := by rw [hh,mul_comm]
  exact (mul_left_cancel₀ (pow_ne_zero N (by norm_num : (2 : R) ≠ 0)) hscaled).symm

end OG.L1
namespace OG
open L1

theorem plucker_compl {R : Type*} [CommRing R] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (hA : IsSkew A) (I : TP.Subset (2*N) N) :
    plucker (lift A) I.val = plucker (lift A) I.valᶜ := by
  exact complement_of_generic (fun J => plucker_compl_domain (genericSkew N) (genericSkew_isSkew N) J) A hA I

end OG
#print axioms OG.plucker_compl
