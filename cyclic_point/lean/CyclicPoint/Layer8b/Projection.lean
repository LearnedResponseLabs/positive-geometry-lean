/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Forms
import CyclicPoint.Layer8b.Geometry
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}

lemma perpProj_transpose (u : Fin N → ℝ) : (perpProj u).transpose=perpProj u := by
  simp [perpProj,Matrix.transpose_vecMulVec]

lemma perpProj_kills (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1) : (perpProj u).mulVec u=0 := by
  simp [perpProj,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,hu]

lemma project_perp (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1) (Z : Matrix (Fin d) (Fin N) ℝ) :
    (Z*perpProj u).mulVec u=0 := by
  rw [← Matrix.mulVec_mulVec,perpProj_kills u hu,Matrix.mulVec_zero]

lemma mul_perpProj (u : Fin N → ℝ) (Z : Matrix (Fin d) (Fin N) ℝ) (hZ : Z.mulVec u=0) :
    Z*perpProj u=Z := by
  simp [perpProj,Matrix.mul_sub,Matrix.mul_vecMulVec,hZ]

lemma perpProj_idem (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1) : perpProj u*perpProj u=perpProj u :=
  mul_perpProj u _ (perpProj_kills u hu)

lemma projected_skew (u : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A) :
    (perpProj u*A*perpProj u).transpose= -(perpProj u*A*perpProj u) := by
  simp [Matrix.transpose_mul,perpProj_transpose,hA,Matrix.mul_assoc]

lemma powerForm_onPerp (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A) :
    OnPerp u (powerForm (perpProj u*A*perpProj u) m) := by
  intro Z
  rw [powerForm_eval _ (projected_skew u A hA), powerForm_eval _ (projected_skew u A hA)]
  congr 1
  simp only [Matrix.transpose_mul,perpProj_transpose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (perpProj u) (perpProj u),perpProj_idem u hu]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (perpProj u) (perpProj u),perpProj_idem u hu]

lemma powerForm_eval_perp (u : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (Z : Matrix (Fin (2*m)) (Fin N) ℝ) (hp : Z.mulVec u=0) :
    formEval (powerForm (perpProj u*A*perpProj u) m) Z = formEval (powerForm A m) Z := by
  have he := mul_perpProj u Z hp
  have ht : perpProj u * Z.transpose = Z.transpose := by
    simpa only [Matrix.transpose_mul,perpProj_transpose] using congrArg Matrix.transpose he
  rw [powerForm_eval _ (projected_skew u A hA),powerForm_eval A hA]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [he,Matrix.mul_assoc (Z*A) (perpProj u),ht]

lemma comassPerp_pos (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1)
    (α : Bases N d → ℝ) (hα : OnPerp u α) (hα0 : α ≠ 0)
    (c : ℝ) (hc : IsComassPerp u α c) : 0<c := by
  apply lt_of_le_of_ne hc.1
  intro h0
  apply hα0
  funext I
  have h := hc.2.1 (coord I*perpProj u) (project_perp u hu (coord I))
  have he := hα (coord I)
  rw [formEval_coord] at he
  rw [← h0,zero_pow (by decide : 2≠0),zero_mul,← he] at h
  change α I=0
  nlinarith [sq_nonneg (α I)]

end CyclicPoint.Layer8b
