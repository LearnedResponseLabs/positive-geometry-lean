/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Top
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma pairBlock_det (m : ℕ) (σ : ℕ → ℝ) :
    (pairBlock (2*m) σ).det = ∏ a ∈ Finset.range m, σ a^2 := by
  let e : Fin 2 × Fin m ≃ Fin (2*m) :=
    (Equiv.prodComm (Fin 2) (Fin m)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
  have he : ∀ (i : Fin 2) (a : Fin m), (e (i,a)).val = i.val+2*a.val := by
    intro i a
    rfl
  have hb : (pairBlock (2*m) σ).submatrix e e =
      Matrix.blockDiagonal (fun a : Fin m => (!![0,σ a.val; -σ a.val,0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.submatrix_apply, pairBlock, he, Matrix.blockDiagonal_apply']
    have ha : Even (2*a.val) := ⟨a.val,by omega⟩
    have hna : ¬ Even (1+2*a.val) := by rintro ⟨v,hv⟩; omega
    have hb : Even (2*b.val) := ⟨b.val,by omega⟩
    have hnb : ¬ Even (1+2*b.val) := by rintro ⟨v,hv⟩; omega
    have hab : a=b ↔ a.val=b.val := Fin.ext_iff
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, hna, hnb, hab, show (1+2*a.val)/2=a.val by omega,
        show (1+2*b.val)/2=b.val by omega] <;>
      split_ifs <;> simp_all <;> omega
  rw [← Matrix.det_submatrix_equiv_self e, hb, Matrix.det_blockDiagonal]
  have hd : ∀ a : Fin m, (!![0,σ a.val; -σ a.val,0] : Matrix (Fin 2) (Fin 2) ℝ).det = σ a.val^2 := by
    intro a
    rw [Matrix.det_fin_two]
    change 0*0 - σ a.val * (-σ a.val) = σ a.val^2
    ring
  simp_rw [hd]
  exact Fin.prod_univ_eq_prod_range (fun a => σ a^2) m

lemma first_compression {n d m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin d) ℝ) (σ : ℕ → ℝ) (hU : Orthonormal U)
    (he : M*U=U*pairBlock d σ) (h : 2*m≤d) :
    (firstColumns U h).transpose*M*firstColumns U h = pairBlock (2*m) σ := by
  have hc : U.transpose*M*U=pairBlock d σ := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc
    _ = (U.transpose*M*U).submatrix (Fin.castLE h) (Fin.castLE h) := by
      ext a b
      rfl
    _ = (pairBlock d σ).submatrix (Fin.castLE h) (Fin.castLE h) := by rw [hc]
    _ = _ := rfl

theorem even_value {n m : ℕ} (hm : 1 ≤ m) (h : 2*m ≤ n) :
    ((firstColumns (evenFourier n) h).transpose * weightedSign (ones n) *
      firstColumns (evenFourier n) h).det = cyclicValue (2*m) n := by
  rw [first_compression _ _ _ (evenFourier_orthonormal n) (evenFourier_eigen n) h,
    pairBlock_det]
  simp [cyclicValue, evenPairs]

theorem odd_value {n m : ℕ} (hm : 1 ≤ m) (h : 2*m ≤ n-1) :
    (n : ℝ) * ((firstColumns (oddFourier n) h).transpose * compressed (ones n) *
      firstColumns (oddFourier n) h).det = cyclicValue (2*m+1) n := by
  rw [first_compression _ _ _ (oddFourier_orthonormal n) (oddFourier_eigen n) h,
    pairBlock_det]
  simp [cyclicValue, oddPairs, show (2*m+1)/2=m by omega]
end CyclicPoint.Layer6
