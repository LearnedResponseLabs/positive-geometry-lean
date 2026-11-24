/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Hermitian
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma diagonal_compression_interlacing {n r : ℕ}
    (d : Fin n → ℝ) (e : Fin r → ℝ) (hd : Antitone d) (he : Antitone e)
    (B : Matrix (Fin n) (Fin r) ℂ) (hB : Bᴴ * B = 1)
    (hD : Bᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * B =
      Matrix.diagonal (fun i => (e i : ℂ)))
    (j : ℕ) (hj : j < r) : e ⟨j,hj⟩ ≤ d ⟨j, lt_of_lt_of_le hj (frame_dimension B hB)⟩ := by
  classical
  have hrn := frame_dimension B hB
  have hjr : j+1 ≤ r := by omega
  have hjn : j ≤ n := by omega
  let c : Fin (j+1) → Fin r := Fin.castLE hjr
  let R : Matrix (Fin n) (Fin (j+1)) ℂ := B.submatrix id c
  have hR : Rᴴ * R = 1 := by
    ext a b
    have hh := congrFun (congrFun hB (c a)) (c b)
    simpa only [R, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, c, (Fin.castLE_injective hjr).eq_iff] using hh
  have hDR : Rᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * R =
      Matrix.diagonal (fun i => (e (c i) : ℂ)) := by
    calc
      _ = (Bᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * B).submatrix c c := by
        ext a b
        rfl
      _ = _ := by
        rw [hD]
        ext a b
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply, c,
          (Fin.castLE_injective hjr).eq_iff]
  let S : Matrix (Fin j) (Fin (j+1)) ℂ := R.submatrix (Fin.castLE hjn) id
  obtain ⟨x,hx,hS⟩ := wide_matrix_kernel S
  let z := R.mulVec x
  have hz : ∀ i : Fin n, i.val < j → z i = 0 := by
    intro i hi
    exact congrFun hS ⟨i.val,hi⟩
  have hnorm : cNorm z = cNorm x := cNorm_frame R hR x
  have hquad : (∑ i, d i * Complex.normSq (z i)) = ∑ a, e (c a) * Complex.normSq (x a) := by
    rw [← cQuad_diagonal, ← cQuad_diagonal, ← hDR, ← cQuad_compression]
  have hlo : e ⟨j,hj⟩ * cNorm x ≤ ∑ a, e (c a) * Complex.normSq (x a) := by
    rw [cNorm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_right (he ?_) (Complex.normSq_nonneg _)
    change a.val ≤ j
    omega
  have hup : (∑ i, d i * Complex.normSq (z i)) ≤
      d ⟨j,by omega⟩ * cNorm z := by
    rw [cNorm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < j
    · simp [hz i hi]
    · exact mul_le_mul_of_nonneg_right (hd (by change j ≤ i.val; omega))
        (Complex.normSq_nonneg _)
  rw [hquad, hnorm] at hup
  exact (mul_le_mul_iff_left₀ (cNorm_pos x hx)).mp (hlo.trans hup)

lemma compression_eigenframes {n r : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin r) (Fin r) ℂ) (d : Fin n → ℝ) (e : Fin r → ℝ)
    (hQ : Qᴴ * Q = 1) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hHU : H * U = U * Matrix.diagonal (fun i => (d i : ℂ)))
    (hKV : (Qᴴ * H * Q) * V = V * Matrix.diagonal (fun i => (e i : ℂ))) :
    (Uᴴ * Q * V)ᴴ * (Uᴴ * Q * V) = 1 ∧
    (Uᴴ * Q * V)ᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * Q * V) =
      Matrix.diagonal (fun i => (e i : ℂ)) := by
  have hUt : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hback : U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ = H := by
    rw [← hHU, Matrix.mul_assoc, hUt, Matrix.mul_one]
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Vᴴ * (Qᴴ * (U * Uᴴ) * Q) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUt, Matrix.mul_one, hQ, Matrix.mul_one, hV]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Vᴴ * (Qᴴ * (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) * Q) * V := by
        simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((Qᴴ * H * Q) * V) := by rw [hback, Matrix.mul_assoc]
      _ = _ := by rw [hKV, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem compression_interlacing {N r : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (Q : Matrix (Fin N) (Fin r) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : (Qᴴ * H * Q).IsHermitian) (j : ℕ) (hj : j < r) :
    topEig hK j ≤ topEig hH j := by
  obtain ⟨U,hU,hHU⟩ := sorted_spectral_frame H hH
  obtain ⟨V,hV,hKV⟩ := sorted_spectral_frame (Qᴴ * H * Q) hK
  obtain ⟨hB,hD⟩ := compression_eigenframes H Q U V
    (fun i => topEig hH i.val) (fun i => topEig hK i.val) hQ hU hV hHU hKV
  exact diagonal_compression_interlacing _ _ (topEig_antitone hH) (topEig_antitone hK)
    (Uᴴ * Q * V) hB hD j hj

end CyclicPoint.Layer8
