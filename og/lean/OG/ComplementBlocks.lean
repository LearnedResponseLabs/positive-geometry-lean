/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Algebra
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix
namespace OG.L1

theorem scaled_block_complement {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B C D F H : Matrix n n R) (c : R)
    (hzero : A * F + B * H = 0) (hscalar : C * F + D * H = c • (1 : Matrix n n R)) :
    (Matrix.fromBlocks A B C D).det * H.det = A.det * c ^ Fintype.card n := by
  have he : Matrix.fromBlocks A B C D * Matrix.fromBlocks 1 F 0 H =
      Matrix.fromBlocks A 0 C (c • (1 : Matrix n n R)) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,hzero,hscalar]
  have hh := congrArg Matrix.det he
  simpa only [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,one_mul,Matrix.det_smul,mul_one] using hh

/-- A shear changes the lift rows while leaving the augmented determinant fixed. -/
theorem augmented_shear_det {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A P Q U V : Matrix n n R) :
    (Matrix.fromBlocks (P+A*U) (Q+A*V) U V).det = (Matrix.fromBlocks P Q U V).det := by
  have he : Matrix.fromBlocks (1 : Matrix n n R) A 0 1 * Matrix.fromBlocks P Q U V =
      Matrix.fromBlocks (P+A*U) (Q+A*V) U V := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [← he,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,one_mul]

end OG.L1
