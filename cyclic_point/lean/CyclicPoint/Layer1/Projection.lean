/- SPDX-License-Identifier: Apache-2.0
Projection cancellation by determinant-preserving star row/column operations.
This direct coordinate argument does not assume that P and M commute. -/
import CyclicPoint.Layer1.Coordinates
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer1
variable {n r k : ℕ}
lemma borderAddRow (B : Matrix (Fin r) (Fin r) ℝ) (v u z : Fin r → ℝ) :
    (starBorder (fun i j => B i j + z i * u j) v u).det = (starBorder B v u).det := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 z) 0
  · rfl
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [starBorder]

lemma borderAddCol (B : Matrix (Fin r) (Fin r) ℝ) (v u w : Fin r → ℝ) :
    (starBorder (fun i j => B i j + v i * w j) v u).det = (starBorder B v u).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (starBorder B v u)]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 (fun j => -w j)) 0
  · rfl
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [Matrix.transpose, starBorder, mul_comm]

lemma projectionLeft (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (i j : Fin n) :
    (projection g * M) i j = M i j - (g i / normSq g) * (∑ l, g l * M l j) := by
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => g i * g j / normSq g
  have hp : projection g = 1 - Q := by
    ext a b
    change ((if a = b then 1 else 0) - g a * g b / normSq g) =
      ((if a = b then 1 else 0) - g a * g b / normSq g)
    rfl
  rw [hp,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  dsimp [Q]
  ring

lemma projectionRight (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (i j : Fin n) :
    (M * projection g) i j = M i j - ((∑ l, M i l * g l) / normSq g) * g j := by
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => g i * g j / normSq g
  have hp : projection g = 1 - Q := by
    ext a b
    change ((if a = b then 1 else 0) - g a * g b / normSq g) =
      ((if a = b then 1 else 0) - g a * g b / normSq g)
    rfl
  rw [hp,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  congr 1
  rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  dsimp [Q]
  ring

lemma contractedProjection (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (I J : Bases n (k+1)) :
    contracted (projection g * M * projection g) g I J = contracted M g I J := by
  unfold contracted
  rw [← borderCofactor, ← borderCofactor]
  let B := M.submatrix (TP.index I) (TP.index J)
  let v := g ∘ TP.index I
  let u := g ∘ TP.index J
  let w : Fin (k+1) → ℝ := fun b => -(∑ l, g l * M l (TP.index J b)) / normSq g
  let z : Fin (k+1) → ℝ := fun a =>
    -(∑ l, (projection g * M) (TP.index I a) l * g l) / normSq g
  have hm : (projection g * M * projection g).submatrix (TP.index I) (TP.index J) =
      fun a b => B a b + v a * w b + z a * u b := by
    ext a b
    change (projection g * M * projection g) (TP.index I a) (TP.index J b) = _
    rw [projectionRight,projectionLeft]
    dsimp [B,v,u,w,z]
    ring
  rw [hm]
  exact (borderAddRow (fun a b => B a b + v a * w b) v u z).trans (borderAddCol B v u w)

theorem projectionElimination (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (hg : g ≠ 0) :
    epsilon (k:=k) g * compound (projection g * M * projection g) * iota g =
      epsilon g * compound M * iota g := by
  rw [contractionCoordinates,contractionCoordinates]
  ext I J
  exact contractedProjection M g I J
end CyclicPoint.Layer1
