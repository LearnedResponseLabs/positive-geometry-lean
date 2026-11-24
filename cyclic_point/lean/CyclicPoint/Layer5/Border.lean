/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Defs
import CyclicPoint.Layer3.RankOne
import CyclicPoint.Layer4.OddNumerator
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {q k : ℕ}

lemma quadratic_cauchyBinet (M : Matrix (Fin q) (Fin q) ℝ) (Z : Matrix (Fin k) (Fin q) ℝ) :
    (Z * M * Z.transpose).det =
      ∑ I, ∑ J, plucker Z I * Layer1.compound M I J * plucker Z J := by
  rw [cauchyBinet_bases]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  have h : (Z * M).submatrix id (TP.index J) = Z * M.submatrix id (TP.index J) := by
    ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [h, cauchyBinet_bases, Finset.sum_mul]
  have ht : (Z.transpose.submatrix (TP.index J) id).det = plucker Z J := Matrix.det_transpose _
  rw [ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem bordered_cauchyBinet (M : Matrix (Fin q) (Fin q) ℝ) (g : Fin q → ℝ)
    (Z : Matrix (Fin (k+1)) (Fin q) ℝ) :
    (border (Z * M * Z.transpose) (Z.mulVec g)).det =
      ∑ I, ∑ J, plucker Z I * Layer1.contracted M g I J * plucker Z J := by
  have hh := quadratic_cauchyBinet (M + 1 • Matrix.vecMulVec g g) Z
  have hu : Z * (M + 1 • Matrix.vecMulVec g g) * Z.transpose =
      Z * M * Z.transpose + Matrix.vecMulVec (Z.mulVec g) (Z.mulVec g) := by
    simp only [one_smul, Matrix.mul_add, Matrix.add_mul]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  rw [hu, det_rankOne_update, quadratic_cauchyBinet] at hh
  have hc := congrArg (fun H : Matrix (Bases q (k+1)) (Bases q (k+1)) ℝ =>
    ∑ I, ∑ J, plucker Z I * H I J * plucker Z J) (compound_rankOne_update (k := k) M g 1)
  simp only [Matrix.add_apply, Matrix.smul_apply, one_smul, add_mul, mul_add,
    Finset.sum_add_distrib] at hc
  simp only [one_smul] at hh
  have hh' := hh.trans hc
  have hb : (border (Z * M * Z.transpose) (Z.mulVec g)).det =
      Layer1.cofactor (Z * M * Z.transpose) (Z.mulVec g) (Z.mulVec g) := by
    rw [← Layer1.borderCofactor]
    let e := finSuccEquiv (k+1)
    have he : (border (Z * M * Z.transpose) (Z.mulVec g)).submatrix e e =
        Layer1.starBorder (Z * M * Z.transpose) (Z.mulVec g) (Z.mulVec g) := by
      ext i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
        simp [e, finSuccEquiv_zero, finSuccEquiv_succ, border, Layer1.starBorder]
    rw [← he, Matrix.det_submatrix_equiv_self]
  rw [hb]
  exact add_left_cancel hh'
end CyclicPoint.Layer5
