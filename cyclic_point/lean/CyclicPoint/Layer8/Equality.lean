/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Interlacing
import CyclicPoint.Layer8.TraceSaturation
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

/-- Equality in the top trace bound forces the selected spectral subspace to be invariant.
The proof resolves strict inequalities by saturation and leaves tied eigenspaces intact. -/
lemma diagonal_compression_equality {n m : ℕ} (hm : m ≤ n) (d : Fin n → ℝ)
    (hd : Antitone d) (B : Matrix (Fin n) (Fin m) ℂ) (hB : Bᴴ * B = 1)
    (hD : Bᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * B =
      Matrix.diagonal (fun a => (d (Fin.castLE hm a) : ℂ))) :
    Matrix.diagonal (fun i => (d i : ℂ)) * B =
      B * Matrix.diagonal (fun a => (d (Fin.castLE hm a) : ℂ)) := by
  classical
  let D := Matrix.diagonal (fun i => (d i : ℂ))
  let P := B * Bᴴ
  have hPB : P * B = B := by
    simp only [P, Matrix.mul_assoc, hB, Matrix.mul_one]
  suffices hPD : P * (D * B) = D * B by
    calc
      _ = P * (D * B) := hPD.symm
      _ = B * (Bᴴ * D * B) := by simp only [P, Matrix.mul_assoc]
      _ = _ := by rw [hD]
  rcases lt_or_eq_of_le hm with hlt | heq
  swap
  · subst n
    have hP : P = 1 := mul_eq_one_comm.mp hB
    simp [hP]
  let w : Fin n → ℝ := fun i => ∑ a, Complex.normSq (B i a)
  have hw0 (i) : 0 ≤ w i := Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _)
  have hw1 (i) : w i ≤ 1 := row_mass_le_one B hB i
  have hmass : ∑ i, w i = m := row_mass_sum B hB
  have htrace : ∑ i, d i * w i = ∑ a : Fin m, d (Fin.castLE hm a) := by
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact column_energy d _ B hD a
  obtain ⟨hhigh,hlow⟩ := spectral_mass_saturation hlt d w hd hw0 hw1 hmass htrace
  let c := d ⟨m,hlt⟩
  have hzero (l : Fin n) (hl : d l < c) (a : Fin m) : B l a = 0 := by
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (B l b))).mp
      (hlow l hl) a (Finset.mem_univ a)
  have hterm (i l : Fin n) (a : Fin m) :
      P i l * ((d l : ℂ)-(c : ℂ)) * B l a =
        (if i = l then 1 else 0) * ((d l : ℂ)-(c : ℂ)) * B l a := by
    rcases lt_trichotomy (d l) c with hl | hl | hl
    · simp [hzero l hl a]
    · simp [hl]
    · rw [show P i l = if i=l then 1 else 0 from saturated_row_projection B hB l (hhigh l hl) i]
  ext i a
  have hshift : (∑ l, P i l * ((d l : ℂ)-(c : ℂ)) * B l a) =
      ((d i : ℂ)-(c : ℂ))*B i a := by
    simp_rw [hterm]
    simp
  have hpentry : ∑ l, P i l * B l a = B i a := congrFun (congrFun hPB i) a
  change (∑ l, P i l * (D * B) l a) = (D * B) i a
  simp only [D, Matrix.diagonal_mul]
  calc
    (∑ l, P i l * ((d l : ℂ) * B l a)) =
        (∑ l, P i l * ((d l : ℂ)-(c : ℂ)) * B l a) +
          (c : ℂ) * (∑ l, P i l * B l a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [hshift, hpentry]; ring

theorem interlacing_equality {N r m : ℕ}
    (H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian)
    (Q : Matrix (Fin N) (Fin r) ℂ) (hQ : Qᴴ * Q = 1)
    (hK : (Qᴴ * H * Q).IsHermitian) (hm : m ≤ r)
    (heq : ∀ j, j < m → topEig hK j = topEig hH j) :
    ∃ Ψ : Matrix (Fin r) (Fin m) ℂ, Ψᴴ * Ψ = 1 ∧
      H * (Q * Ψ) = (Q * Ψ) * Matrix.diagonal (fun j : Fin m => (topEig hH j.val : ℂ)) := by
  classical
  obtain ⟨U,hU,hHU⟩ := sorted_spectral_frame H hH
  obtain ⟨V,hV,hKV⟩ := sorted_spectral_frame (Qᴴ * H * Q) hK
  let B := Uᴴ * Q * V
  obtain ⟨hB,hD⟩ := compression_eigenframes H Q U V
    (fun i => topEig hH i.val) (fun i => topEig hK i.val) hQ hU hV hHU hKV
  let Ψ := V.submatrix id (Fin.castLE hm)
  let R := B.submatrix id (Fin.castLE hm)
  have hΨ : Ψᴴ * Ψ = 1 := by
    ext a b
    have hh := congrFun (congrFun hV (Fin.castLE hm a)) (Fin.castLE hm b)
    simpa only [Ψ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, (Fin.castLE_injective hm).eq_iff] using hh
  have hR : Rᴴ * R = 1 := by
    ext a b
    have hh := congrFun (congrFun hB (Fin.castLE hm a)) (Fin.castLE hm b)
    simpa only [R, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply, (Fin.castLE_injective hm).eq_iff] using hh
  have hmn : m ≤ N := hm.trans (frame_dimension Q hQ)
  have hDR : Rᴴ * Matrix.diagonal (fun i : Fin N => (topEig hH i.val : ℂ)) * R =
      Matrix.diagonal (fun a : Fin m => (topEig hH (Fin.castLE hmn a).val : ℂ)) := by
    calc
      _ = (Bᴴ * Matrix.diagonal (fun i : Fin N => (topEig hH i.val : ℂ)) * B).submatrix
          (Fin.castLE hm) (Fin.castLE hm) := by ext a b; rfl
      _ = _ := by
        rw [hD]
        ext a b
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply, (Fin.castLE_injective hm).eq_iff,
          heq a.val a.isLt]
  have hInv := diagonal_compression_equality hmn (fun i => topEig hH i.val)
    (topEig_antitone hH) R hR hDR
  have hUt : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUR : U * R = Q * Ψ := by
    have hh : R = Uᴴ * (Q * Ψ) := by ext i a; simp only [R, B, Ψ, Matrix.mul_assoc]; rfl
    rw [hh, ← Matrix.mul_assoc, hUt, Matrix.one_mul]
  refine ⟨Ψ,hΨ,?_⟩
  calc
    H * (Q * Ψ) = H * (U * R) := by rw [hUR]
    _ = U * (Matrix.diagonal (fun i : Fin N => (topEig hH i.val : ℂ)) * R) := by
      rw [← Matrix.mul_assoc, hHU, Matrix.mul_assoc]
    _ = _ := by rw [hInv, ← Matrix.mul_assoc, hUR]; rfl

end CyclicPoint.Layer8
