/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CyclicPoint.Layer3
namespace CyclicPoint.AllRank
variable {q r m : ℕ}

lemma frame_eq_project_of_space (Q R : Matrix (Fin q) (Fin r) ℝ)
    (hQ : Orthonormal Q) (h : columnSpace R ⊆ columnSpace Q) :
    R = Q * (Q.transpose * R) := by
  classical
  ext i j
  have hj : (fun a => R a j) ∈ columnSpace R := by
    refine ⟨Pi.single j 1, ?_⟩
    funext a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨v, hv⟩ := h hj
  have hh : Q.mulVec (Q.transpose.mulVec (Q.mulVec v)) = Q.mulVec v := by
    have hi : Q.transpose.mulVec (Q.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    rw [hi]
  rw [hv] at hh
  exact (congrFun hh i).symm

lemma compression_det_space (A : Matrix (Fin q) (Fin q) ℝ)
    (Q R : Matrix (Fin q) (Fin r) ℝ) (hQ : Orthonormal Q) (hR : Orthonormal R)
    (h : columnSpace Q = columnSpace R) :
    (Q.transpose * A * Q).det = (R.transpose * A * R).det := by
  let B := Q.transpose * R
  have hR' : R = Q * B := frame_eq_project_of_space Q R hQ h.ge
  have hB : B.transpose * B = 1 := by
    calc
      B.transpose * B = B.transpose * (Q.transpose * Q) * B := by rw [hQ, Matrix.mul_one]
      _ = (Q * B).transpose * (Q * B) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hR']; exact hR
  have hd : B.det * B.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hB
  rw [hR']
  have hh : (Q * B).transpose * A * (Q * B) = B.transpose * (Q.transpose * A * Q) * B := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hh, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    _ = (Q.transpose * A * Q).det * 1 := (mul_one _).symm
    _ = _ := by rw [← hd]; ring

lemma diagonalization (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin q) (Fin q) ℝ, Orthonormal U ∧
      U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
  let U : Matrix (Fin q) (Fin q) ℝ := hA.eigenvectorUnitary
  have hstar : (star hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ) = U.transpose := by
    simp [U, Matrix.star_eq_conjTranspose]
  refine ⟨U, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [hstar] at h
    exact h
  · have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [Unitary.conjStarAlgAut_star_apply, hstar, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq] using h

lemma compression_conjugate (A U : Matrix (Fin q) (Fin q) ℝ) (hU : Orthonormal U)
    (Q : Matrix (Fin q) (Fin r) ℝ) :
    (U.transpose * Q).transpose * (U.transpose * A * U) * (U.transpose * Q) =
      Q.transpose * A * Q := by
  have ht : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = Q.transpose * (U * U.transpose) * A * (U * U.transpose) * Q := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [ht]; simp

theorem top_value_congr (A A' : Matrix (Fin q) (Fin q) ℝ) (h : A.charpoly = A'.charpoly)
    (Q Q' : Matrix (Fin q) (Fin r) ℝ) (hQ : IsTopEigenspace A Q) (hQ' : IsTopEigenspace A' Q') :
    (Q.transpose * A * Q).det = (Q'.transpose * A' * Q').det := by
  have hA := Matrix.isHermitian_iff_isSymm.mpr hQ.1
  have hA' := Matrix.isHermitian_iff_isSymm.mpr hQ'.1
  have hd : hA.eigenvalues = hA'.eigenvalues := (hA.eigenvalues_eq_eigenvalues_iff hA').mpr h
  obtain ⟨U, hU, hu⟩ := diagonalization A hA
  obtain ⟨V, hV, hv⟩ := diagonalization A' hA'
  have hT := top_conjugate A U hU Q hQ
  have hT' := top_conjugate A' V hV Q' hQ'
  rw [hu, hd] at hT
  rw [hv] at hT'
  have hh := compression_det_space (Matrix.diagonal hA'.eigenvalues)
    (U.transpose * Q) (V.transpose * Q') hT.2.1 hT'.2.1
    (topEigenspace_unique _ _ _ hT hT')
  have hc := compression_conjugate A U hU Q
  rw [hu, hd] at hc
  have hc' := compression_conjugate A' V hV Q'
  rw [hv] at hc'
  rw [hc, hc'] at hh
  exact hh

lemma eval_gram_negative_square (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.transpose = -M) (x : ℝ) :
    (gram M).charpoly.eval (-x^2) = (-1 : ℝ)^q * (M.charpoly.eval x)^2 := by
  classical
  have ht : Matrix.scalar (Fin q) x + M = (Matrix.scalar (Fin q) x - M).transpose := by
    simp [Matrix.transpose_sub, hM]
  have hp : Matrix.scalar (Fin q) (-x^2) - gram M =
      -((Matrix.scalar (Fin q) x - M) * (Matrix.scalar (Fin q) x + M)) := by
    simp [gram, hM, Matrix.sub_mul, Matrix.mul_add, Matrix.scalar, pow_two]
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal]
    split_ifs <;> ring
  rw [Matrix.eval_charpoly, hp, Matrix.det_neg, Matrix.det_mul, ht,
    Matrix.det_transpose, Fintype.card_fin, ← pow_two, Matrix.eval_charpoly]

lemma gram_charpoly_congr (M M' : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.transpose = -M) (hM' : M'.transpose = -M') (h : M.charpoly = M'.charpoly) :
    (gram M).charpoly = (gram M').charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0 : ℝ)).mono
  intro t ht
  have hx : (Real.sqrt (-t))^2 = -t := Real.sq_sqrt (by linarith [show t < 0 from ht])
  have hh := eval_gram_negative_square M hM (Real.sqrt (-t))
  have hh' := eval_gram_negative_square M' hM' (Real.sqrt (-t))
  rw [hx, neg_neg, h] at hh
  rw [hx, neg_neg] at hh'
  exact hh.trans hh'.symm

theorem skew_top_value_congr (M M' : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.transpose = -M) (hM' : M'.transpose = -M') (h : M.charpoly = M'.charpoly)
    (Q Q' : Matrix (Fin q) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) (hQ' : IsTopEigenspace (gram M') Q') :
    (Q.transpose * M * Q).det = (Q'.transpose * M' * Q').det := by
  have hh := top_value_congr _ _ (gram_charpoly_congr M M' hM hM' h) Q Q' hQ hQ'
  have hs := invariant_gram_det M Q _ hQ.2.1 (skew_top_invariant M hM Q hQ)
  have hs' := invariant_gram_det M' Q' _ hQ'.2.1 (skew_top_invariant M' hM' Q' hQ')
  have hn := skew_det_nonneg _ (skew_compression M hM Q)
  have hn' := skew_det_nonneg _ (skew_compression M' hM' Q')
  nlinarith
end CyclicPoint.AllRank
