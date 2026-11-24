/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.WedgeValue
import CyclicPoint.Layer8b.Projection
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

theorem wedge_line_rigid (u : Fin N → ℝ) (hu : u ⬝ᵥ u = 1) (α : Bases N d → ℝ) (hα : OnPerp u α)
    (hα0 : α ≠ 0) (c : ℝ) (hc : IsComassPerp u α c) (Z : Matrix (Fin (d+1)) (Fin N) ℝ) :
    Attains (wedgeOne u α) c Z ↔
      ∃ Z' : Matrix (Fin d) (Fin N) ℝ, Z'.mulVec u = 0 ∧ Attains α c Z' ∧
        SamePlane Z (Matrix.of (Fin.cons u fun i => Z' i)) := by
  constructor
  · intro hz
    have hcpos := comassPerp_pos u hu α hα hα0 c hc
    obtain ⟨Q,R,hQ,hR,he,hp⟩ := adapt_rows Z hz.1 u
    let T := Q.transpose.submatrix Fin.succ id
    have hT : T.mulVec u=0 := funext hp
    have hTo := tail_orthonormal Q hQ
    have hG : T*T.transpose=1 := hTo
    have hb := hc.2.1 T hT
    rw [hG,Matrix.det_one,mul_one] at hb
    have hh := hz.2
    rw [he,formEval_rowChange,gram_rowChange,mul_pow,Matrix.transpose_transpose,hQ,
      Matrix.det_one,mul_one] at hh
    have hval : (formEval (wedgeOne u α) Q.transpose)^2=c^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hR)
      simpa only [mul_comm] using hh
    rw [wedge_eval_adapted u α _ hp,mul_pow] at hval
    have hdot := unit_dot_bound u _ hu (head_unit Q hQ)
    have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg (Q.transpose 0 ⬝ᵥ u))
    have ht : (Q.transpose 0 ⬝ᵥ u)^2=1 := by
      nlinarith [sq_pos_of_pos hcpos]
    have hu' := unit_dot_rigid u _ hu (head_unit Q hQ) ht
    have ha : Attains α c T := by
      refine ⟨Layer5.orthonormal_fullRank _ hTo,?_⟩
      rw [hG,Matrix.det_one,mul_one]
      simpa only [ht,one_mul] using hval
    have hsp : SamePlane Z Q.transpose := by
      rw [he]
      exact Layer5.samePlane_rowChange Q.transpose R hR
    refine ⟨T,hT,ha,hsp.trans ?_⟩
    change SamePlane Q.transpose (consRows u T)
    rw [hu']
    exact (head_scale_samePlane Q.transpose _ (by intro h; simp [h] at ht)).symm
  · rintro ⟨T,hp,ha,hsp⟩
    exact attains_of_samePlane _ c Z (consRows u T) (cons_attains u hu α c T hp ha) hsp

end CyclicPoint.Layer8b
