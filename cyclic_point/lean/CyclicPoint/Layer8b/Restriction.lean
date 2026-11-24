/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}

theorem pullback_eval {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (Y : Matrix (Fin k) (Fin d) ℝ) :
    formEval (pullback α S) Y = formEval α (Y * S.transpose) := by
  classical
  have hm (J : Bases N k) :
      (Y * S.transpose).submatrix id (TP.index J) = Y * S.transpose.submatrix id (TP.index J) := by
    ext i j
    rfl
  simp only [formEval, pullback, plucker, hm, cauchyBinet_bases, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro I _
  have he : ((S.submatrix id (TP.index I)).transpose.submatrix id (TP.index J)) =
      ((S.transpose.submatrix id (TP.index J)).submatrix (TP.index I) id) := rfl
  rw [he]
  ring

theorem pullback_powerForm (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (S : Matrix (Fin N) (Fin d) ℝ) :
    pullback (powerForm A m) S = powerForm (S.transpose * A * S) m := by
  funext I
  change formEval (powerForm A m) (S.submatrix id (TP.index I)).transpose = _
  rw [powerForm_eval A hA]
  unfold powerForm
  congr 1

lemma image_gram {k : ℕ} (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (Y : Matrix (Fin k) (Fin d) ℝ) :
    (Y * S.transpose) * (Y * S.transpose).transpose = Y * Y.transpose := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.transpose S, hS, Matrix.one_mul]

lemma image_fullRank {k : ℕ} (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (Y : Matrix (Fin k) (Fin d) ℝ) :
    FullRowRank Y ↔ FullRowRank (Y * S.transpose) := by
  change Function.Injective Y.vecMul ↔ Function.Injective (Y * S.transpose).vecMul
  constructor
  · intro h a b hab
    apply h
    have hh := congrArg (fun v => v ᵥ* S) hab
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hS, Matrix.mul_one] using hh
  · intro h a b hab
    apply h
    simpa only [← Matrix.vecMul_vecMul, hab]

theorem pullback_attains {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (c : ℝ) (Y : Matrix (Fin k) (Fin d) ℝ) :
    Attains (pullback α S) c Y ↔ Attains α c (Y * S.transpose) := by
  simp only [Attains, pullback_eval, image_gram S hS, ← image_fullRank S hS]

end CyclicPoint.Layer8b
