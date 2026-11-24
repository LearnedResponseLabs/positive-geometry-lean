/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Forms
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d : ℕ}

theorem wedgeOne_eval (η : Fin N → ℝ) (α : Bases N d → ℝ) (Z : Matrix (Fin (d+1)) (Fin N) ℝ) :
    formEval (wedgeOne η α) Z =
      ∑ i : Fin (d+1), (-1 : ℝ) ^ (i : ℕ) * (Z i ⬝ᵥ η) * formEval α (Z.submatrix i.succAbove id) := by
  let ell : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x ⬝ᵥ η
      map_add' := fun x y => add_dotProduct x y η
      map_smul' := fun a x => smul_dotProduct a x η }
  let G := AlternatingMap.alternatizeUncurryFin (ell.smulRight (formAlt α))
  have hg (X : Matrix (Fin (d+1)) (Fin N) ℝ) :
      G X = ∑ i : Fin (d+1), (-1 : ℝ)^i.val * (X i ⬝ᵥ η) *
        formEval α (X.submatrix i.succAbove id) := by
    calc
      G X = ∑ i : Fin (d+1), (-1 : ℤ)^i.val •
          ((ell.smulRight (formAlt α)) (X i)) (i.removeNth (fun j => X j)) :=
        AlternatingMap.alternatizeUncurryFin_apply _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [zsmul_eq_mul]
        simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]
        change (-1 : ℝ)^i.val * ((X i ⬝ᵥ η) *
          formAlt α (X.submatrix i.succAbove id)) = _
        rw [formAlt_apply]
        ring
  have hc (J : Bases N (d+1)) : G (coord J) = wedgeOne η α J := by
    rw [hg]
    simp only [coord_remove, formEval_coord, coord, single_one_dotProduct, wedgeOne]
  have he := alternating_eq_sum_minors G Z
  change G Z = ∑ I, plucker Z I * G (coord I) at he
  rw [hg] at he
  rw [he]
  simp only [formEval, hc, mul_comm]

lemma wedgeOne_smul (a : ℝ) (η : Fin N → ℝ) (α : Bases N d → ℝ) :
    wedgeOne (a • η) α = a • wedgeOne η α := by
  funext J
  simp only [wedgeOne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma wedgeOne_zero (η : Fin N → ℝ) : wedgeOne η (0 : Bases N d → ℝ) = 0 := by
  funext J
  simp [wedgeOne]

lemma wedge_eval_adapted (u : Fin N → ℝ) (α : Bases N d → ℝ)
    (Z : Matrix (Fin (d+1)) (Fin N) ℝ) (h : ∀ i : Fin d, Z i.succ ⬝ᵥ u = 0) :
    formEval (wedgeOne u α) Z = (Z 0 ⬝ᵥ u) * formEval α (Z.submatrix Fin.succ id) := by
  rw [wedgeOne_eval, Fin.sum_univ_succ]
  simp [h, Fin.succAbove_zero]

end CyclicPoint.Layer8b
