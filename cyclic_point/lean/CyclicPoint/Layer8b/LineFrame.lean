/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Geometry
import CyclicPoint.Layer8b.WedgeEval
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

def consRows (u : Fin N → ℝ) (Z : Matrix (Fin d) (Fin N) ℝ) :
    Matrix (Fin (d+1)) (Fin N) ℝ := Matrix.of (Fin.cons u fun i => Z i)

lemma cons_eval (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1) (α : Bases N d → ℝ)
    (Z : Matrix (Fin d) (Fin N) ℝ) (hZ : Z.mulVec u=0) :
    formEval (wedgeOne u α) (consRows u Z) = formEval α Z := by
  rw [wedge_eval_adapted u α (consRows u Z) (fun i => congrFun hZ i)]
  change (u ⬝ᵥ u) * formEval α Z = formEval α Z
  rw [hu,one_mul]

lemma cons_gram (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1)
    (Z : Matrix (Fin d) (Fin N) ℝ) (hZ : Z.mulVec u=0) :
    (consRows u Z * (consRows u Z).transpose).det = (Z*Z.transpose).det := by
  let G := consRows u Z * (consRows u Z).transpose
  have h0 : G 0 0=1 := hu
  have hs (i : Fin d) : G 0 i.succ=0 := by
    change u ⬝ᵥ Z i=0
    rw [dotProduct_comm]
    exact congrFun hZ i
  have ht : G.submatrix Fin.succ Fin.succ = Z*Z.transpose := rfl
  change G.det=_
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0,hs,Fin.succAbove_zero,ht]

lemma fullRank_of_gram_ne_zero (Z : Matrix (Fin d) (Fin N) ℝ)
    (h : (Z*Z.transpose).det ≠ 0) : FullRowRank Z := by
  change Function.Injective Z.vecMul
  intro a b hab
  apply Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  simpa only [← Matrix.vecMul_vecMul] using congrArg (fun v => v ᵥ* Z.transpose) hab

lemma cons_fullRank (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1)
    (Z : Matrix (Fin d) (Fin N) ℝ) (hZ : Z.mulVec u=0) (hf : FullRowRank Z) :
    FullRowRank (consRows u Z) := by
  apply fullRank_of_gram_ne_zero
  rw [cons_gram u hu Z hZ]
  exact (Layer5.gram_pos Z hf).ne'

lemma tail_orthonormal (Q : Matrix (Fin N) (Fin (d+1)) ℝ) (hQ : Orthonormal Q) :
    Orthonormal (Q.submatrix id Fin.succ) := by
  ext i j
  have h := congrFun (congrFun hQ i.succ) j.succ
  simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
    Matrix.one_apply,Fin.succ_inj] using h

lemma head_unit (Q : Matrix (Fin N) (Fin (d+1)) ℝ) (hQ : Orthonormal Q) :
    Q.transpose 0 ⬝ᵥ Q.transpose 0=1 := by
  have h := congrFun (congrFun hQ 0) 0
  change (∑ a, Q a 0 * Q a 0)=1
  simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

lemma cons_attains (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1) (α : Bases N d → ℝ) (c : ℝ)
    (Z : Matrix (Fin d) (Fin N) ℝ) (hZ : Z.mulVec u=0) (ha : Attains α c Z) :
    Attains (wedgeOne u α) c (consRows u Z) := by
  refine ⟨cons_fullRank u hu Z hZ ha.1,?_⟩
  rw [cons_eval u hu α Z hZ,cons_gram u hu Z hZ]
  exact ha.2

lemma head_scale_samePlane (Z : Matrix (Fin (d+1)) (Fin N) ℝ) (t : ℝ) (ht : t ≠ 0) :
    SamePlane (consRows (t • Z 0) (Z.submatrix Fin.succ id)) Z := by
  let D : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.diagonal (Fin.cons t fun _ => 1)
  have hD : D.det ≠ 0 := by simp [D,Matrix.det_diagonal,Fin.prod_univ_succ,ht]
  have he : D*Z=consRows (t • Z 0) (Z.submatrix Fin.succ id) := by
    ext i j
    cases i using Fin.cases <;> simp [D,consRows,Matrix.diagonal_mul]
  simpa only [he] using Layer5.samePlane_rowChange Z D hD

end CyclicPoint.Layer8b
