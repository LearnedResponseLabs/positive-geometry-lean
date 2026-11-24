/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer8

lemma isAlt_of_skew {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) : IsAlt A := by
  refine ⟨hA, fun i => ?_⟩
  have h := congrFun (congrFun hA i) i
  change A i i = -A i i at h
  linarith

theorem powerForm_eval {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (Z : Matrix (Fin (2*m)) (Fin N) ℝ) :
    formEval (powerForm A m) Z = pf (Z * A * Z.transpose) := by
  rw [pf_rect Z A (isAlt_of_skew A hA)]
  apply Finset.sum_congr rfl
  intro I _
  exact mul_comm _ _

lemma powerForm_eval_sq {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (Z : Matrix (Fin (2*m)) (Fin N) ℝ) :
    (formEval (powerForm A m) Z)^2 = (Z * A * Z.transpose).det := by
  rw [powerForm_eval A hA Z]
  exact pf_sq _ (isAlt_congr A (isAlt_of_skew A hA) Z)

lemma formEval_rowChange {N k : ℕ} (α : Bases N k → ℝ)
    (Z : Matrix (Fin k) (Fin N) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    formEval α (R * Z) = R.det * formEval α Z := by
  simp only [formEval, rowChangeMinor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  ring

end CyclicPoint.Layer8
