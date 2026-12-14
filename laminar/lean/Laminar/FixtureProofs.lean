/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Circuits
import Laminar.Fixtures
noncomputable section
open scoped Matrix
namespace Laminar.Fixtures
open Laminar
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

@[simp] lemma cons_five {α : Type*} {m : ℕ} (x : α) (v : Fin (m+5) → α) :
    Matrix.vecCons x v (5 : Fin (m+6)) = v 4 := rfl

lemma orient_three (X : Config n 3) (s : Fin 4 → Fin n) :
    orient X s =
      (X (s 1) 0 * (X (s 2) 1 * X (s 3) 2 - X (s 2) 2 * X (s 3) 1) -
       X (s 1) 1 * (X (s 2) 0 * X (s 3) 2 - X (s 2) 2 * X (s 3) 0) +
       X (s 1) 2 * (X (s 2) 0 * X (s 3) 1 - X (s 2) 1 * X (s 3) 0)) -
      (X (s 0) 0 * (X (s 2) 1 * X (s 3) 2 - X (s 2) 2 * X (s 3) 1) -
       X (s 0) 1 * (X (s 2) 0 * X (s 3) 2 - X (s 2) 2 * X (s 3) 0) +
       X (s 0) 2 * (X (s 2) 0 * X (s 3) 1 - X (s 2) 1 * X (s 3) 0)) +
      (X (s 0) 0 * (X (s 1) 1 * X (s 3) 2 - X (s 1) 2 * X (s 3) 1) -
       X (s 0) 1 * (X (s 1) 0 * X (s 3) 2 - X (s 1) 2 * X (s 3) 0) +
       X (s 0) 2 * (X (s 1) 0 * X (s 3) 1 - X (s 1) 1 * X (s 3) 0)) -
      (X (s 0) 0 * (X (s 1) 1 * X (s 2) 2 - X (s 1) 2 * X (s 2) 1) -
       X (s 0) 1 * (X (s 1) 0 * X (s 2) 2 - X (s 1) 2 * X (s 2) 0) +
       X (s 0) 2 * (X (s 1) 0 * X (s 2) 1 - X (s 1) 1 * X (s 2) 0)) := by
  simp [orient, homog, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  ring

theorem moment6_circuit : circuitCoeff moment6 first5 = ![12, -48, 72, -48, 12] := by
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff,circuitCoeff, orient_three, moment6, first5, Fin.succAbove]

theorem moment6_blocked : ¬ Separable moment6 alternating6 := by
  apply not_separable_of_circuit moment6 alternating6 first5
  right
  intro i
  simp only [moment6_circuit]
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff, alternating6, first5]

theorem moment6_stays_blocked (X : ℝ → Config 6 3) (hX : ContinuousOn X (Set.Icc 0 1)) (h0 : X 0 = moment6)
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t)) : ¬ Separable (X 1) alternating6 := by
  apply gp_path_keeps_block X hX hgp alternating6 first5 (Fin.castSucc_injective 5)
  rw [h0]
  right
  intro i
  simp only [moment6_circuit]
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff, alternating6, first5]

theorem fillA_blocked : ¬ Separable fillA colourAB := by
  apply not_separable_of_circuit fillA colourAB ![0,1,3,4,5]
  left
  intro i
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff,circuitCoeff, orient_three, fillA, colourAB, Fin.succAbove]

theorem fillB_separable : Separable fillB colourAB := by
  refine ⟨![-1015/11, 2, 917/12], -1, ?_⟩
  intro i
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff,fillB, colourAB, dotProduct, Fin.sum_univ_succ]

theorem fillAB_same_fill_orientations :
    ∀ q ∈ fillQuads, SignType.sign (orient fillA q) = SignType.sign (orient fillB q) := by
  intro q hq
  simp only [fillQuads, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;>
    subst q <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff,orient_three, fillA, fillB, sign_apply]

theorem no_gp_path_fillA_fillB :
    ¬ ∃ X : ℝ → Config 6 3, ContinuousOn X (Set.Icc 0 1) ∧ X 0 = fillA ∧ X 1 = fillB ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t) := by
  rintro ⟨X,hX,h0,h1,hgp⟩
  have h := gp_path_orient X hX hgp ![1,3,4,5] (by decide)
  rw [h0,h1] at h
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff,orient_three, fillA, fillB, sign_apply] at h
end Laminar.Fixtures
