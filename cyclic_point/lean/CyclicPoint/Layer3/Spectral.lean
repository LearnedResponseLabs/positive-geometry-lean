/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Bridge
import Mathlib.Analysis.Matrix.Spectrum
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma eigen_dichotomy {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace A Q)
    (v : Fin n → ℝ) (a : ℝ) (hv : A.mulVec v = a • v) :
    v ∈ columnSpace Q ∨ perpendicular Q v := by
  let y := Q.mulVec (Q.transpose.mulVec v)
  let x := v-y
  have hy : y ∈ columnSpace Q := ⟨Q.transpose.mulVec v, rfl⟩
  have hx : perpendicular Q x := by
    apply perpendicular_of_transpose_zero
    simp [x, y, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, show Q.transpose * Q = 1 from hQ.2.1]
  have hey : A.mulVec y = a • y := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec v Q Q.transpose]
    rw [Matrix.mulVec_mulVec, projection_commutes A Q hQ,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have hex : A.mulVec x = a • x := by
    simp [x, Matrix.mulVec_sub, hv, hey, smul_sub]
  by_cases hy0 : y = 0
  · right
    simpa only [x, hy0, sub_zero] using hx
  by_cases hx0 : x = 0
  · left
    have he : v = y := sub_eq_zero.mp hx0
    exact he ▸ hy
  have h := hQ.2.2.2 y hy x hx hy0 hx0
  simp only [quadratic, hey, hex, dotProduct_smul, smul_eq_mul] at h
  nlinarith

lemma top_conjugate {n r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : IsTopEigenspace A Q) :
    IsTopEigenspace (U.transpose * A * U) (U.transpose * Q) := by
  have hUt : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  have hback : U * (U.transpose * Q) = Q := by rw [← Matrix.mul_assoc, hUt, Matrix.one_mul]
  have hinv : A*U = U*(U.transpose*A*U) := by
    simp only [← Matrix.mul_assoc, hUt, Matrix.one_mul]
  refine ⟨compression_symmetric A U hQ.1, ?_, ?_, ?_⟩
  · change (U.transpose * Q).transpose * (U.transpose * Q) = 1
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, hback] using (show Q.transpose * Q = 1 from hQ.2.1)
  · obtain ⟨D,hD⟩ := hQ.2.2.1
    refine ⟨D, ?_⟩
    calc
      (U.transpose*A*U)*(U.transpose*Q) = U.transpose*A*Q := by
        rw [Matrix.mul_assoc, hback]
      _ = (U.transpose*Q)*D := by rw [Matrix.mul_assoc, hD, Matrix.mul_assoc]
  · intro y hy x hx hy0 hx0
    have hy' : U.mulVec y ∈ columnSpace Q := by
      obtain ⟨v,rfl⟩ := hy
      exact ⟨v, by rw [Matrix.mulVec_mulVec, hback]⟩
    have hx' : perpendicular Q (U.mulVec x) := by
      rintro z ⟨v,rfl⟩
      have hh := hx ((U.transpose*Q).mulVec v) ⟨v,rfl⟩
      rw [← hback, ← Matrix.mulVec_mulVec, frame_dot U hU]
      exact hh
    have hne : ∀ v : Fin n → ℝ, v ≠ 0 → U.mulVec v ≠ 0 := by
      intro v hv hz
      have he := congrArg U.transpose.mulVec hz
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at he
      exact hv he
    have hh := hQ.2.2.2 _ hy' _ hx' (hne y hy0) (hne x hx0)
    simpa only [frame_dot U hU, frame_quadratic A U hU _ hinv] using hh

lemma compound_diagonal {n r : ℕ} (d : Fin n → ℝ) :
    Layer1.compound (r:=r) (Matrix.diagonal d) =
      Matrix.diagonal (fun I : Bases n r => ∏ a, d (TP.index I a)) := by
  classical
  ext I J
  by_cases he : I = J
  · subst J
    have hi : Function.Injective (TP.index I) :=
      Subtype.val_injective.comp (I.1.orderIsoOfFin I.2).injective
    have h : (Matrix.diagonal d).submatrix (TP.index I) (TP.index I) =
        Matrix.diagonal (fun a => d (TP.index I a)) := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, hi.eq_iff]
    simp [Layer1.compound, h]
  · have hn : ¬ I.1 ⊆ J.1 := by
      intro h
      exact he (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [I.2, J.2])))
    obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp hn
    let a : Fin r := (I.1.orderIsoOfFin I.2).symm ⟨i, hi⟩
    have ha : TP.index I a = i :=
      congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨i, hi⟩)
    have hz : ∀ b, ((Matrix.diagonal d).submatrix (TP.index I) (TP.index J)) a b = 0 := by
      intro b
      have hne : i ≠ TP.index J b := by
        intro hh
        exact hj (hh ▸ (J.1.orderIsoOfFin J.2 b).property)
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, ha, hne]
    simpa [Layer1.compound, Matrix.diagonal_apply, he] using Matrix.det_eq_zero_of_row_eq_zero a hz

lemma single_perp_row {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (i : Fin n)
    (h : perpendicular Q (Pi.single i 1)) : Q i = 0 := by
  funext j
  have hh := h (Q.mulVec (Pi.single j 1)) ⟨_, rfl⟩
  simpa only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using hh

lemma single_range_projection {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (i : Fin n) (hi : Pi.single i 1 ∈ columnSpace Q) :
    Q.mulVec (Q i) = Pi.single i 1 := by
  have he : Q.transpose.mulVec (Pi.single i 1) = Q i := by
    funext j
    simp [Matrix.mulVec_single_one, Matrix.transpose_apply]
  rw [← he]
  obtain ⟨v,hv⟩ := hi
  rw [← hv, Matrix.mulVec_mulVec v Q.transpose Q, hQ, Matrix.one_mulVec]

lemma diagonal_eigen {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    (Matrix.diagonal d).mulVec (Pi.single i 1) = d i • Pi.single i 1 := by
  ext j
  simp [Matrix.diagonal_mulVec_single, Pi.single_apply, Pi.smul_apply]

lemma diagonal_top_support {n r : ℕ} (d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (Matrix.diagonal d) Q)
    (I : Bases n r) (hI : pluckerOf Q I ≠ 0) :
    (∀ i ∈ I.1, Pi.single i 1 ∈ columnSpace Q) ∧
    (∀ j ∉ I.1, Q j = 0) := by
  classical
  have hin : ∀ i ∈ I.1, Pi.single i 1 ∈ columnSpace Q := by
    intro i hi
    rcases eigen_dichotomy (Matrix.diagonal d) Q hQ (Pi.single i 1) (d i)
      (diagonal_eigen d i) with h | h
    · exact h
    · exfalso
      apply hI
      let a : Fin r := (I.1.orderIsoOfFin I.2).symm ⟨i,hi⟩
      have ha : TP.index I a = i :=
        congrArg Subtype.val ((I.1.orderIsoOfFin I.2).apply_symm_apply ⟨i,hi⟩)
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro b
      change Q (TP.index I a) b = 0
      rw [ha, single_perp_row Q i h]
      rfl
  refine ⟨hin, ?_⟩
  intro j hj
  have he : (Q.submatrix (TP.index I) id).mulVec (Q j) = 0 := by
    funext a
    have hi := hin (TP.index I a) (I.1.orderIsoOfFin I.2 a).property
    have hh := congrFun (single_range_projection Q hQ.2.1 _ hi) j
    have hne : j ≠ TP.index I a := by
      intro h
      exact hj (h ▸ (I.1.orderIsoOfFin I.2 a).property)
    have hz : dotProduct (Q j) (Q (TP.index I a)) = 0 := by
      simpa [Matrix.mulVec, Pi.single_apply, Ne.symm hne] using hh
    change dotProduct (Q (TP.index I a)) (Q j) = 0
    rw [dotProduct_comm]
    exact hz
  have hu : IsUnit (Q.submatrix (TP.index I) id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hI)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  simpa using he

lemma diagonal_top_order {n r : ℕ} (d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (Matrix.diagonal d) Q)
    (I : Bases n r) (hI : pluckerOf Q I ≠ 0) :
    ∀ i ∈ I.1, ∀ j ∉ I.1, d j < d i := by
  classical
  obtain ⟨hin,hout⟩ := diagonal_top_support d Q hQ I hI
  intro i hi j hj
  have hp : perpendicular Q (Pi.single j 1) := by
    apply perpendicular_of_transpose_zero
    simpa [Matrix.mulVec_single_one, Matrix.transpose_apply, Matrix.row] using (show (fun a => Q j a) = 0 from hout j hj)
  have hn : ∀ k : Fin n, (Pi.single k (1:ℝ) : Fin n → ℝ) ≠ 0 := by
    intro k hk
    have hh := congrFun hk k
    simpa using hh
  have hh := hQ.2.2.2 _ (hin i hi) _ hp (hn i) (hn j)
  simpa [quadratic, diagonal_eigen, dotProduct_smul, single_one_dotProduct] using hh

lemma ordered_subset_product {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (I J : Finset (Fin n)) (hcard : I.card = J.card)
    (horder : ∀ i ∈ I, ∀ j ∉ I, d j ≤ d i) :
    (∏ j ∈ J, d j) ≤ ∏ i ∈ I, d i := by
  classical
  let e : ↥(J \ I) ≃ ↥(I \ J) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact Finset.card_sdiff_comm hcard.symm)
  have hh : (∏ j ∈ J \ I, d j) ≤ ∏ i ∈ I \ J, d i := by
    rw [← Finset.prod_coe_sort (J \ I) d, ← Finset.prod_coe_sort (I \ J) d]
    calc
      (∏ j : ↥(J \ I), d j) ≤ ∏ j : ↥(J \ I), d (e j) := by
        apply Finset.prod_le_prod
        · intro j _; exact hd j
        · intro j _
          exact horder (e j) (Finset.mem_sdiff.mp (e j).property).1 j
            (Finset.mem_sdiff.mp j.property).2
      _ = _ := Fintype.prod_equiv e _ (fun i => d i) (fun _ => rfl)
  rw [← Finset.prod_inter_mul_prod_sdiff J I d,
    ← Finset.prod_inter_mul_prod_sdiff I J d, Finset.inter_comm J I]
  exact mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg (fun i _ => hd i))

lemma subset_product_index {n r : ℕ} (d : Fin n → ℝ) (I : Bases n r) :
    (∏ a, d (TP.index I a)) = ∏ i ∈ I.1, d i := by
  calc
    (∏ a, d (TP.index I a)) = ∏ i : I.1, d i :=
      Fintype.prod_equiv (I.1.orderIsoOfFin I.2).toEquiv _ _ (fun _ => rfl)
    _ = _ := Finset.prod_coe_sort _ _

lemma diagonal_top_det {n r : ℕ} (d : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (Matrix.diagonal d) Q)
    (I : Bases n r) (hI : pluckerOf Q I ≠ 0) :
    (∏ a, d (TP.index I a)) = (Q.transpose * Matrix.diagonal d * Q).det := by
  obtain ⟨D,hD⟩ := hQ.2.2.1
  have hh := congrFun (invariantPlucker (Matrix.diagonal d) Q D hD) I
  rw [compound_diagonal] at hh
  have hh' : (∏ a, d (TP.index I a)) * pluckerOf Q I = D.det * pluckerOf Q I := by
    simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using hh
  have he := mul_right_cancel₀ hI hh'
  rw [compression_eq _ Q hQ.2.1 D hD] at he
  exact he

lemma diagonal_top_bound {n r : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (Matrix.diagonal d) Q)
    (x : Bases n r → ℝ) :
    dotProduct x ((Layer1.compound (Matrix.diagonal d)).mulVec x) ≤
      (Q.transpose * Matrix.diagonal d * Q).det * dotProduct x x := by
  classical
  obtain ⟨I,hI⟩ := Function.ne_iff.mp (plucker_ne_zero Q hQ.2.1)
  have hp : ∀ J : Bases n r, (∏ a, d (TP.index J a)) ≤
      (Q.transpose * Matrix.diagonal d * Q).det := by
    intro J
    rw [← diagonal_top_det d Q hQ I hI, subset_product_index, subset_product_index]
    exact ordered_subset_product d hd I.1 J.1 (I.2.trans J.2.symm)
      (fun i hi j hj => (diagonal_top_order d Q hQ I hI i hi j hj).le)
  rw [compound_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  have h := mul_le_mul_of_nonneg_right (hp J) (sq_nonneg (x J))
  nlinarith

lemma conjugate_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (x : κ → ℝ) :
    dotProduct x ((U.transpose*A*U).mulVec x) =
      dotProduct (U.mulVec x) (A.mulVec (U.mulVec x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

lemma orthogonal_norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix ι κ ℝ) (hU : U.transpose*U = 1) (x : κ → ℝ) :
    dotProduct (U.mulVec x) (U.mulVec x) = dotProduct x x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

theorem compound_gram_top_bound {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram M) Q)
    (x : Bases n r → ℝ) :
    dotProduct x ((Layer1.compound (gram M)).mulVec x) ≤
      (Q.transpose * gram M * Q).det * dotProduct x x := by
  classical
  have hA : (gram M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hQ.1
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hstar : (star hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = U.transpose := by
    simp [U, Matrix.star_eq_conjTranspose]
  have hU : Orthonormal U := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hstar] at h
    exact h
  have hUt : U*U.transpose = 1 := mul_eq_one_comm.mp hU
  have hdiag : U.transpose * gram M * U = Matrix.diagonal d := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, hstar, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using h
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    have h := PG.LinearAlgebra.normSq_nonneg (M.mulVec (U.mulVec (Pi.single i 1)))
    rw [← dot_self_eq_pg, ← gram_quadratic, quadratic,
      ← conjugate_quadratic, hdiag] at h
    simpa [Matrix.mulVec_diagonal, single_one_dotProduct] using h
  have ht := top_conjugate (gram M) U hU Q hQ
  rw [hdiag] at ht
  have hcompression : (U.transpose*Q).transpose * Matrix.diagonal d * (U.transpose*Q) =
      Q.transpose * gram M * Q := by
    rw [← hdiag]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Q.transpose*U*(U.transpose*gram M*U)*(U.transpose*Q) =
          Q.transpose*(U*U.transpose)*gram M*(U*U.transpose)*Q := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUt]; simp
  let V := Layer1.compound (r:=r) U
  have hV : V.transpose*V = 1 := compound_orthogonal U hU
  have hVt : V*V.transpose = 1 := mul_eq_one_comm.mp hV
  have hC : V.transpose * Layer1.compound (gram M) * V =
      Layer1.compound (r:=r) (Matrix.diagonal d) := by
    rw [← hdiag, compound_mul, compound_mul, compound_transpose]
  have hb := diagonal_top_bound d hd (U.transpose*Q) ht (V.transpose.mulVec x)
  rw [hcompression, ← hC, conjugate_quadratic, Matrix.mulVec_mulVec, hVt,
    Matrix.one_mulVec] at hb
  have hn : dotProduct (V.transpose.mulVec x) (V.transpose.mulVec x) = dotProduct x x :=
    orthogonal_norm V.transpose (by simpa using hVt) x
  rwa [hn] at hb

end CyclicPoint.Layer3
