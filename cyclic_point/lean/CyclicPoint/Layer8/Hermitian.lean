/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma topEig_antitone {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) : Antitone (fun j : Fin N => topEig hH j.val) := by
  intro a b hab
  simp only [topEig, dif_pos a.isLt, dif_pos b.isLt]
  exact hH.eigenvalues₀_antitone hab

/-- Put the spectral theorem in the descending order used by the frozen interface. -/
lemma sorted_spectral_frame {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ, Uᴴ * U = 1 ∧
      H * U = U * Matrix.diagonal (fun j : Fin N => (topEig hH j.val : ℂ)) := by
  classical
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin N ≃ Fin N := (finCongr (Fintype.card_fin N).symm).trans e
  let V : Matrix (Fin N) (Fin N) ℂ := hH.eigenvectorUnitary
  let U : Matrix (Fin N) (Fin N) ℂ := V.submatrix id f
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  refine ⟨U, ?_, ?_⟩
  · ext a b
    have hh := congrFun (congrFun hV (f a)) (f b)
    simpa only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, f.injective.eq_iff] using hh
  · ext i j
    rw [Matrix.mul_diagonal]
    have hh := congrFun (hH.mulVec_eigenvectorBasis (f j)) i
    have he : hH.eigenvalues (f j) = topEig hH j.val := by
      simp [Matrix.IsHermitian.eigenvalues, topEig, f, e]
    simpa [U, V, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, he,
      RCLike.real_smul_eq_coe_smul, mul_comm] using hh

/-- Squared Euclidean length, in finite coordinates. -/
def cNorm {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

/-- Real part of the Hermitian quadratic form. -/
def cQuad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (dotProduct (star x) (H.mulVec x)).re

lemma cNorm_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ cNorm x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (x i))

lemma cNorm_eq_zero {n : ℕ} (x : Fin n → ℂ) : cNorm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (x j))).mp hx i
        (Finset.mem_univ i))
  · rintro rfl
    simp [cNorm]

lemma cNorm_pos {n : ℕ} (x : Fin n → ℂ) (hx : x ≠ 0) : 0 < cNorm x :=
  lt_of_le_of_ne (cNorm_nonneg x) (Ne.symm (mt (cNorm_eq_zero x).mp hx))

lemma cNorm_eq_re_dot {n : ℕ} (x : Fin n → ℂ) :
    cNorm x = (dotProduct (star x) x).re := by
  simp only [cNorm, dotProduct, map_sum, Complex.add_re, Complex.re_sum,
    Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma cInner_mulVec {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (x : Fin r → ℂ) (y : Fin n → ℂ) :
    dotProduct (star (Q.mulVec x)) y = dotProduct (star x) (Qᴴ.mulVec y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma cNorm_frame {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) (hQ : Qᴴ * Q = 1)
    (x : Fin r → ℂ) : cNorm (Q.mulVec x) = cNorm x := by
  simp only [cNorm_eq_re_dot, cInner_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma cQuad_compression {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (x : Fin r → ℂ) :
    cQuad H (Q.mulVec x) = cQuad (Qᴴ * H * Q) x := by
  simp only [cQuad, cInner_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma cQuad_diagonal {n : ℕ} (d : Fin n → ℝ) (x : Fin n → ℂ) :
    cQuad (Matrix.diagonal (fun i => (d i : ℂ))) x = ∑ i, d i * Complex.normSq (x i) := by
  simp only [cQuad, Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Complex.star_def]
  rw [← mul_assoc, mul_comm (starRingEnd ℂ (x i)) (d i : ℂ), mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma frame_dimension {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) (hQ : Qᴴ * Q = 1) : r ≤ n := by
  have hi : Function.Injective Q.mulVecLin := by
    intro x y hxy
    have h := congrArg Qᴴ.mulVec hxy
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa using h

lemma wide_matrix_kernel {j : ℕ} (B : Matrix (Fin j) (Fin (j+1)) ℂ) :
    ∃ x : Fin (j+1) → ℂ, x ≠ 0 ∧ B.mulVec x = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := B.mulVecLin) (by simp)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x, hx0, hx⟩

end CyclicPoint.Layer8
