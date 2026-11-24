/- SPDX-License-Identifier: Apache-2.0
Double Laplace in star-first coordinates; independent lower and upper vectors. -/
import CyclicPoint.Layer1.Defs
import Mathlib.Tactic.Ring
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {n r k : ℕ}
theorem borderCofactor (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (v u : Fin (k+1) → ℝ) : (starBorder B v u).det = cofactor B v u := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [starBorder, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, zero_add]
  unfold cofactor
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.det_succ_row_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hm :
      ((starBorder B v u).submatrix a.succ.succAbove Fin.succ).submatrix
        Fin.succ b.succAbove = B.submatrix a.succAbove b.succAbove := by
    ext i j
    change starBorder B v u (a.succ.succAbove i.succ) (b.succAbove j).succ = _
    simp [starBorder]
  change (-1 : ℝ)^(a.val+1) * -v a *
    ((-1 : ℝ)^b.val * (starBorder B v u) (a.succ.succAbove 0) b.succ *
      (((starBorder B v u).submatrix a.succ.succAbove Fin.succ).submatrix
        Fin.succ b.succAbove).det) = _
  rw [hm]
  simp only [Fin.succ_succAbove_zero, starBorder, Fin.cons_zero, Fin.cons_succ,
    pow_add, pow_one]
  ring

lemma det_row_column_scale (B : Matrix (Fin r) (Fin r) ℝ) (s t : Fin r → ℝ) :
    (Matrix.of fun a b => s a * B a b * t b).det =
      (∏ a, s a) * (∏ b, t b) * B.det := by
  calc
    _ = (Matrix.of fun a b => s a * (t b * B a b)).det := by
      congr 1; ext a b; simp only [Matrix.of_apply]; ring
    _ = (∏ a, s a) * (Matrix.of fun a b => t b * B a b).det :=
      Matrix.det_mul_column s (Matrix.of fun a b => t b * B a b)
    _ = _ := by rw [Matrix.det_mul_row t B]; ring

theorem borderScaling (B : Matrix (Fin r) (Fin r) ℝ) (s t : Fin r → ℝ) :
    (starBorder (fun a b => s a * B a b * t b) s t).det =
      (∏ a, s a) * (∏ b, t b) * (starBorder B (fun _ => 1) (fun _ => 1)).det := by
  have h : starBorder (fun a b => s a * B a b * t b) s t =
      Matrix.of (fun (a b : Fin (r+1)) => (Fin.cons 1 s : Fin (r+1) → ℝ) a *
        starBorder B (fun _ => 1) (fun _ => 1) a b * (Fin.cons 1 t : Fin (r+1) → ℝ) b) := by
    ext a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
      simp [starBorder]
  rw [h, det_row_column_scale]
  simp [Fin.prod_univ_succ]

theorem oddFactorization (s : Fin n → ℝ) (I J : Bases n (k+1)) :
    contracted (weightedSign s) (distinguished s) I J =
      minorScale s I * minorScale s J *
        (starBorder ((signMatrix n).submatrix (TP.index I) (TP.index J))
          (fun _ => 1) (fun _ => 1)).det := by
  unfold contracted
  rw [← borderCofactor]
  have hm : (weightedSign s).submatrix (TP.index I) (TP.index J) =
      fun a b => (s ∘ TP.index I) a *
        ((signMatrix n).submatrix (TP.index I) (TP.index J)) a b *
          (s ∘ TP.index J) b := by
    ext a b
    simp [weightedSign, Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hm]
  exact borderScaling _ _ _
end CyclicPoint.Layer1
