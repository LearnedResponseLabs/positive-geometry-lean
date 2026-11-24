/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Equality
import Mathlib.Data.Matrix.ColumnRowPartitioned
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma hermitian_eigenframes_orthogonal {n r s : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (X : Matrix (Fin n) (Fin r) ℂ) (Y : Matrix (Fin n) (Fin s) ℂ)
    (d : Fin r → ℝ) (e : Fin s → ℝ)
    (hX : H*X=X*Matrix.diagonal (fun a => (d a : ℂ)))
    (hY : H*Y=Y*Matrix.diagonal (fun b => (e b : ℂ)))
    (hne : ∀ a b, d a≠e b) : Xᴴ*Y=0 := by
  have hd : (Matrix.diagonal (fun a => (d a : ℂ)))ᴴ=Matrix.diagonal (fun a => (d a : ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,eq_comm]
  have he : Xᴴ*H=Matrix.diagonal (fun a => (d a : ℂ))*Xᴴ := by
    have h := congrArg Matrix.conjTranspose hX
    simpa only [Matrix.conjTranspose_mul,hH.eq,hd] using h
  ext a b
  have heq := congrArg (fun M => Xᴴ*M) hY
  rw [← Matrix.mul_assoc Xᴴ H Y,he,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ Y] at heq
  have hh := congrFun (congrFun heq a) b
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
  have hz : ((d a : ℂ)-(e b : ℂ))*(Xᴴ*Y) a b=0 := by linear_combination hh
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne a b))

lemma two_families_complete {m : ℕ} (X Y : Matrix (Fin (2*m)) (Fin m) ℂ)
    (hX : Xᴴ*X=1) (hY : Yᴴ*Y=1) (hXY : Xᴴ*Y=0) : X*Xᴴ+Y*Yᴴ=1 := by
  have hYX : Yᴴ*X=0 := by
    have h := congrArg Matrix.conjTranspose hXY
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using h
  let e : Fin (2*m) ≃ Fin m ⊕ Fin m :=
    (finCongr (by omega : 2*m=m+m)).trans finSumFinEquiv.symm
  have h : Matrix.fromRows Xᴴ Yᴴ * Matrix.fromCols X Y = 1 := by
    rw [Matrix.fromRows_mul_fromCols,hX,hY,hXY,hYX]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply]
  have hh := (Matrix.fromCols_mul_fromRows_eq_one_comm e X Y Xᴴ Yᴴ).mpr h
  simpa only [Matrix.fromCols_mul_fromRows] using hh

lemma two_families_row_zero {n m : ℕ} (Q : Matrix (Fin n) (Fin (2*m)) ℂ)
    (X Y : Matrix (Fin (2*m)) (Fin m) ℂ)
    (hc : X*Xᴴ+Y*Yᴴ=1) (i : Fin n)
    (hx : ∀ a, (Q*X) i a=0) (hy : ∀ a, (Q*Y) i a=0) : ∀ a, Q i a=0 := by
  have he : Q=(Q*X)*Xᴴ+(Q*Y)*Yᴴ := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_add,hc,Matrix.mul_one]
  intro a
  rw [he,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp [hx,hy]

end CyclicPoint.Layer8
