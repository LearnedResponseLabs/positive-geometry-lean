/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.EqualityValues
import CyclicPoint.Layer8.TraceSaturation
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma samePlane_fullRank {n r : ℕ} (Z W : Matrix (Fin r) (Fin n) ℝ)
    (hW : FullRowRank W) (h : SamePlane Z W) : FullRowRank Z := by
  have he := (Layer5.samePlane_range Z W).mp h
  have hw : Function.Injective W.vecMulLinear := hW
  have hd := LinearMap.finrank_range_of_inj hw
  have hh := Z.vecMulLinear.finrank_range_add_finrank_ker
  rw [he,hd] at hh
  have hk : LinearMap.ker Z.vecMulLinear=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp hk

lemma tail_zero_samePlane {n r : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Orthonormal U) (hr : r ≤ n) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (ht : ∀ i : Fin n, r ≤ i.val → ∀ a, (U.transpose*Q) i a=0) :
    SamePlane Q.transpose (firstColumns U hr).transpose := by
  let W := U.transpose*Q
  let B : Matrix (Fin r) (Fin r) ℝ := W.submatrix (Fin.castLE hr) id
  let P := firstColumns U hr
  have hP : Orthonormal P := firstColumns_orthonormal U hU hr
  have hut : U*U.transpose=1 := mul_eq_one_comm.mp hU
  have he : Q=P*B := by
    have hback : Q=U*W := by dsimp [W]; rw [← Matrix.mul_assoc,hut,Matrix.one_mul]
    rw [hback]
    ext i a
    change (∑ j, U i j*W j a) = ∑ b : Fin r, U i (Fin.castLE hr b)*W (Fin.castLE hr b) a
    rw [← sum_prefix hr (fun j => U i j*W j a)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val<r
    · rw [if_pos hj]
    · rw [if_neg hj]
      have hw : W j a=0 := ht j (by omega) a
      rw [hw,mul_zero]
  have hB : B.transpose*B=1 := by
    have hh : Q.transpose*Q=1 := hQ
    rw [he] at hh
    simp only [Matrix.transpose_mul,Matrix.mul_assoc] at hh
    rw [← Matrix.mul_assoc P.transpose P,hP,Matrix.one_mul] at hh
    exact hh
  have hdet : B.transpose.det≠0 := by
    have hh := congrArg Matrix.det hB
    simp only [Matrix.det_mul,Matrix.det_one,Matrix.det_transpose] at hh ⊢
    intro h; simp [h] at hh
  rw [he,Matrix.transpose_mul]
  exact Layer5.samePlane_rowChange P.transpose B.transpose hdet

lemma attains_of_samePlane {n r : ℕ} (α : Bases n r → ℝ) (c : ℝ)
    (Z W : Matrix (Fin r) (Fin n) ℝ) (hW : Attains α c W) (h : SamePlane Z W) :
    Attains α c Z := by
  have hz := samePlane_fullRank Z W hW.1 h
  obtain ⟨R,hR,rfl⟩ := (Layer5.samePlane_iff_rowChange Z W hz hW.1).mp h
  refine ⟨hz,?_⟩
  rw [formEval_rowChange,mul_pow,hW.2,gram_rowChange]
  ring

end CyclicPoint.Layer8
