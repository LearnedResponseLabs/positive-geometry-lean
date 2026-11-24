/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Bridge
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma det_cons_zero_column {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    Matrix.det (Fin.cons (Fin.cons 1 u) (fun a => Fin.cons 0 (B a)) :
      Matrix (Fin (r+1)) (Fin (r+1)) ℝ) = B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.submatrix, Fin.cons_zero, Fin.cons_succ, Fin.zero_succAbove,
    Fin.val_zero, pow_zero, one_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

lemma det_cons_zero_row {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    Matrix.det (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun a => Fin.cons (v a) (B a)) :
      Matrix (Fin (r+1)) (Fin (r+1)) ℝ) = B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.submatrix, Fin.cons_zero, Fin.cons_succ, Fin.zero_succAbove,
    Fin.val_zero, pow_zero, one_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

theorem det_rankOne_update {r : ℕ} (B : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (v u : Fin (r+1) → ℝ) :
    (B + Matrix.vecMulVec v u).det = B.det + Layer1.cofactor B v u := by
  let H : Matrix (Fin (r+1+1)) (Fin (r+1+1)) ℝ :=
    Fin.cons (Fin.cons 1 u) (fun a => Fin.cons (-v a) (B a))
  have hrow : Matrix.det (Fin.cons (Fin.cons 1 u)
      (fun a => Fin.cons 0 ((B + Matrix.vecMulVec v u) a)) :
        Matrix (Fin (r+1+1)) (Fin (r+1+1)) ℝ) = H.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 v) 0 rfl
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [H, Matrix.vecMulVec]
  rw [det_cons_zero_column] at hrow
  have hupdate : H = Matrix.updateRow (Layer1.starBorder B v u) 0
      (Fin.cons 1 (fun _ => 0) + Fin.cons 0 u) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [H, Matrix.updateRow, Layer1.starBorder]
  rw [hrow, hupdate, Matrix.det_updateRow_add]
  have hfirst : Matrix.updateRow (Layer1.starBorder B v u) 0 (Fin.cons 1 (fun _ => 0)) =
      Fin.cons (Fin.cons 1 (fun _ => 0)) (fun a => Fin.cons (-v a) (B a)) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [Matrix.updateRow, Layer1.starBorder]
  have hsecond : Matrix.updateRow (Layer1.starBorder B v u) 0 (Fin.cons 0 u) =
      Layer1.starBorder B v u := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [Matrix.updateRow, Layer1.starBorder]
  rw [hfirst, hsecond, det_cons_zero_row, Layer1.borderCofactor]

theorem compound_rankOne_update {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (c : ℝ) :
    Layer1.compound (r:=k+1) (M + c • Matrix.vecMulVec g g) =
      Layer1.compound M + c • Layer1.contracted (k:=k) M g := by
  ext I J
  have h : (M + c • Matrix.vecMulVec g g).submatrix (TP.index I) (TP.index J) =
      M.submatrix (TP.index I) (TP.index J) +
        Matrix.vecMulVec (fun a => c*g (TP.index I a)) (fun b => g (TP.index J b)) := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.vecMulVec, mul_assoc]
  change ((M + c • Matrix.vecMulVec g g).submatrix (TP.index I) (TP.index J)).det = _
  rw [h, det_rankOne_update]
  change _ + _ = _ + c * Layer1.cofactor _ _ _
  congr 1
  simp only [Layer1.cofactor, Finset.mul_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end CyclicPoint.Layer3
