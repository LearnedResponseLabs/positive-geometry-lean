/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.LineFrame
import CyclicPoint.Layer8b.Reduction
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

lemma wedge_bound_orthonormal (u : Fin N → ℝ) (hu : u ⬝ᵥ u=1)
    (α : Bases N d → ℝ) (c : ℝ) (hc : IsComassPerp u α c)
    (Q : Matrix (Fin N) (Fin (d+1)) ℝ) (hQ : Orthonormal Q)
    (hp : ∀ i : Fin d, Q.transpose i.succ ⬝ᵥ u=0) :
    (formEval (wedgeOne u α) Q.transpose)^2 ≤ c^2 := by
  let T := Q.transpose.submatrix Fin.succ id
  have hT : T.mulVec u=0 := funext hp
  have hG : T*T.transpose=1 := tail_orthonormal Q hQ
  have hb := hc.2.1 T hT
  rw [hG,Matrix.det_one,mul_one] at hb
  rw [wedge_eval_adapted u α Q.transpose hp,mul_pow]
  calc
    _ ≤ (Q.transpose 0 ⬝ᵥ u)^2*c^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ 1*c^2 := mul_le_mul_of_nonneg_right (unit_dot_bound u _ hu (head_unit Q hQ)) (sq_nonneg _)
    _ = c^2 := one_mul _

theorem wedge_line_comass (u : Fin N → ℝ) (hu : u ⬝ᵥ u = 1) (α : Bases N d → ℝ) (hα : OnPerp u α)
    (c : ℝ) (hc : IsComassPerp u α c) : IsComass (wedgeOne u α) c := by
  refine ⟨hc.1,?_,?_⟩
  · intro Z
    by_cases hz : FullRowRank Z
    · obtain ⟨Q,R,hQ,hR,rfl,hp⟩ := adapt_rows Z hz u
      rw [formEval_rowChange,gram_rowChange,mul_pow,Matrix.transpose_transpose,hQ,
        Matrix.det_one,mul_one]
      have hb := mul_le_mul_of_nonneg_left (wedge_bound_orthonormal u hu α c hc Q hQ hp) (sq_nonneg R.det)
      simpa only [mul_comm] using hb
    · rw [formEval_eq_zero_of_not_fullRank _ Z hz]
      simpa using mul_nonneg (sq_nonneg c) (gram_nonneg Z)
  · obtain ⟨Z,hp,hf,he⟩ := hc.2.2
    exact ⟨consRows u Z,cons_attains u hu α c Z hp ⟨hf,he⟩⟩

end CyclicPoint.Layer8b
