/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementWord
import OG.ComplementLift
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.L1

theorem selected_block_det_parity {R : Type*} [CommRing R] {N : ℕ}
    (U V : Matrix (Fin N) (Fin (2*N)) R)
    (I : Finset (Fin (2*N))) (hI : I.card = N) (hC : Iᶜ.card = N) :
    (Matrix.fromBlocks (U.submatrix id (I.orderEmbOfFin hI)) (U.submatrix id (Iᶜ.orderEmbOfFin hC))
      (V.submatrix id (I.orderEmbOfFin hI)) (V.submatrix id (Iᶜ.orderEmbOfFin hC))).det =
    (∏ a ∈ I, (-1 : R)^a.val) *
      (Matrix.fromBlocks (U.submatrix id (evenWord N)) (U.submatrix id (oddWord N))
        (V.submatrix id (evenWord N)) (V.submatrix id (oddWord N))).det := by
  have hne (i j) : I.orderEmbOfFin hI i ≠ Iᶜ.orderEmbOfFin hC j := by
    intro h
    have hi : I.orderEmbOfFin hI i ∈ I := (I.orderIsoOfFin hI i).property
    have hj : Iᶜ.orderEmbOfFin hC j ∈ Iᶜ := (Iᶜ.orderIsoOfFin hC j).property
    exact (Finset.mem_compl.mp hj) (h ▸ hi)
  rw [append_block_det U V _ _ (I.orderEmbOfFin hI).injective (Iᶜ.orderEmbOfFin hC).injective hne,
    append_block_det U V _ _ (evenWord_injective N) (oddWord_injective N) even_odd_ne,
    even_odd_word_sign]
  have hs : (wordSign (Fin.append (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hC)) : R) *
      (triangleSign N : R) = ∏ a ∈ I, (-1 : R)^a.val := by
    simpa only [Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_neg,Int.cast_one] using
      congrArg (Int.cast : ℤ → R) (split_word_sign I hI hC)
  have ht : (triangleSign N : R)*(triangleSign N : R) = 1 := by
    simpa only [Int.cast_mul,Int.cast_one] using congrArg (Int.cast : ℤ → R) (triangleSign_square N)
  rw [← hs]
  symm
  calc
    _ = (wordSign (Fin.append (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hC)) : R) *
        TP.maxMinor (augmentedLinear U V) Finset.univ * ((triangleSign N : R)*(triangleSign N : R)) := by ring
    _ = _ := by rw [ht,mul_one]

theorem colEquiv_even {N : ℕ} (j : Fin N) : (colEquiv N).symm (evenWord N j) = (j,0) := by
  apply (colEquiv N).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [evenWord,colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem colEquiv_odd {N : ℕ} (j : Fin N) : (colEquiv N).symm (oddWord N j) = (j,1) := by
  apply (colEquiv N).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [oddWord,colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem linear_even_odd {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    (linearLift A).submatrix id (evenWord N) = 1+A ∧
    (linearLift A).submatrix id (oddWord N) = 1-A ∧
    (dualLinear N (R := R)).submatrix id (evenWord N) = 1 ∧
    (dualLinear N (R := R)).submatrix id (oddWord N) = -1 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext r j
  all_goals simp [linearLift,dualLinear,Matrix.submatrix_apply,colEquiv_even,colEquiv_odd,
    dualLift,eta,Matrix.mul_diagonal,lift_zero_apply,lift,Matrix.one_apply]

theorem augmented_lift_det {R : Type*} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (I : Finset (Fin (2*N))) (hI : I.card = N) (hC : Iᶜ.card = N) :
    (Matrix.fromBlocks ((linearLift A).submatrix id (I.orderEmbOfFin hI))
      ((linearLift A).submatrix id (Iᶜ.orderEmbOfFin hC))
      ((dualLinear N).submatrix id (I.orderEmbOfFin hI))
      ((dualLinear N).submatrix id (Iᶜ.orderEmbOfFin hC))).det =
      (∏ a ∈ I, (-1 : R)^a.val) * (-2)^N := by
  rw [selected_block_det_parity]
  obtain ⟨h1,h2,h3,h4⟩ := linear_even_odd A
  rw [h1,h2,h3,h4]
  have he : (Matrix.fromBlocks (1+A) (1-A) (1 : Matrix (Fin N) (Fin N) R) (-1)).det =
      (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) R) (1 : Matrix (Fin N) (Fin N) R) 1 (-1)).det := by
    simpa only [Matrix.mul_one,Matrix.mul_neg,sub_eq_add_neg] using
      augmented_shear_det A (1 : Matrix (Fin N) (Fin N) R) 1 1 (-1)
  rw [he,Matrix.det_fromBlocks_one₁₁,Matrix.one_mul]
  have hm : -(1 : Matrix (Fin N) (Fin N) R)-1 = (-2 : R) • (1 : Matrix (Fin N) (Fin N) R) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [hm,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

end OG.L1
