/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.SpectralIdentification
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

def complexify {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℂ :=
  A.map Complex.ofReal

def hermitianize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • complexify A

@[simp] lemma complexify_mul {n r k : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin k) ℝ) : complexify (A*B) = complexify A * complexify B := by
  ext i j
  simp [complexify,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul]

@[simp] lemma complexify_transpose {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    complexify A.transpose = (complexify A)ᴴ := by
  ext i j
  simp [complexify,Matrix.conjTranspose_apply]

@[simp] lemma complexify_one (n : ℕ) : complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  simp only [complexify,Matrix.map_apply,Matrix.one_apply]
  split_ifs <;> norm_num

lemma complexify_frame {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Layer3.Orthonormal Q) : (complexify Q)ᴴ * complexify Q = 1 := by
  rw [← complexify_transpose, ← complexify_mul, show Q.transpose*Q=1 from hQ, complexify_one]

lemma hermitianize_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) : (hermitianize A).IsHermitian := by
  change (hermitianize A)ᴴ = hermitianize A
  ext i j
  have hh := congrFun (congrFun hA i) j
  change A j i = -A i j at hh
  simp [hermitianize,complexify,Matrix.conjTranspose_apply,hh,star_smul,Complex.star_def,
    Complex.conj_I,smul_eq_mul]

lemma hermitianize_compression {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) :
    (complexify Q)ᴴ * hermitianize A * complexify Q = hermitianize (Q.transpose*A*Q) := by
  simp only [hermitianize,complexify_mul,complexify_transpose,Matrix.mul_smul,Matrix.smul_mul]

lemma complexify_injective {n r : ℕ} : Function.Injective (complexify (n:=n) (r:=r)) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

end CyclicPoint.Layer8
