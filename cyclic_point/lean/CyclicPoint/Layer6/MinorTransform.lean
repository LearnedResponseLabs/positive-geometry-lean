/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Positivity
import Mathlib.LinearAlgebra.Vandermonde
noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix
namespace CyclicPoint.Layer6

lemma normSq_wave (t : ℝ) : Complex.normSq (wave t) = 1 := by
  simp only [Complex.normSq_apply, wave_re, wave_im]
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma wave_neg (t : ℝ) : wave (-t) = conj (wave t) := by
  apply Complex.ext <;> simp [wave]
lemma wave_expand (t : ℝ) : wave t = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  apply Complex.ext <;> simp only [wave, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

def pairIndex (m : ℕ) : Fin 2 × Fin m ≃ Fin (2*m) :=
  (Equiv.prodComm (Fin 2) (Fin m)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
@[simp] lemma pairIndex_val (m : ℕ) (i : Fin 2) (a : Fin m) :
    (pairIndex m (i,a)).val = i.val+2*a.val := rfl

def pairConvert (m : ℕ) : Matrix (Fin (2*m)) (Fin (2*m)) ℂ :=
  (Matrix.blockDiagonal (fun _ : Fin m => (!![1,Complex.I; 1,-Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))).submatrix
    (pairIndex m).symm (pairIndex m).symm

lemma pairConvert_det (m : ℕ) : (pairConvert m).det = (-2*Complex.I)^m := by
  rw [pairConvert, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  have h : (!![1,Complex.I; 1,-Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).det = -2*Complex.I := by
    rw [Matrix.det_fin_two]
    change 1 * (-Complex.I) - Complex.I * 1 = _
    ring
  simp [h]

lemma pairConvert_mul {m d : ℕ} (A : Matrix (Fin (2*m)) (Fin d) ℂ)
    (i : Fin 2) (a : Fin m) (j : Fin d) :
    (pairConvert m * A) (pairIndex m (i,a)) j =
      A (pairIndex m (0,a)) j + (if i=0 then Complex.I else -Complex.I) * A (pairIndex m (1,a)) j := by
  classical
  rw [Matrix.mul_apply, ← (pairIndex m).sum_comp]
  simp only [pairConvert, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply', Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

lemma normSq_det_permute {k : ℕ} (e : Equiv.Perm (Fin k)) (A : Matrix (Fin k) (Fin k) ℂ) :
    Complex.normSq (A.submatrix e id).det = Complex.normSq A.det := by
  rw [Matrix.det_permute, map_mul]
  have h : Complex.normSq ((Equiv.Perm.sign e : ℤˣ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  rw [h, one_mul]

def oddConvert (m : ℕ) : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℂ :=
  fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b)
    (fun a => Fin.cases 0 (pairConvert m a) b) a
lemma oddConvert_det (m : ℕ) : (oddConvert m).det = (-2*Complex.I)^m := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [oddConvert, Fin.cases_zero, Fin.cases_succ, Fin.val_zero,
    pow_zero, one_mul, mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  convert pairConvert_det m using 1
  congr 1
lemma oddConvert_mul_zero {m d : ℕ} (A : Matrix (Fin (2*m+1)) (Fin d) ℂ) (j : Fin d) :
    (oddConvert m * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, oddConvert]
lemma oddConvert_mul_succ {m d : ℕ} (A : Matrix (Fin (2*m+1)) (Fin d) ℂ)
    (a : Fin (2*m)) (j : Fin d) :
    (oddConvert m * A) a.succ j = (pairConvert m * A.submatrix Fin.succ id) a j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, oddConvert]
end CyclicPoint.Layer6
