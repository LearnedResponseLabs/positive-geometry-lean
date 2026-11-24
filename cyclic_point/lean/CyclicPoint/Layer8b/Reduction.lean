/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b

lemma part_eq_eval_div {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    part X = (formEval (allOnes n k) X)^2 / (X * X.transpose).det := by
  simp only [part, PG.participation, Layer4.total_eq_sum_plucker,
    Layer5.squares_gram, formEval, allOnes, one_mul]

lemma gram_nonneg {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ (X * X.transpose).det := by
  rw [Layer5.gram_plucker]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eval_zero_of_gram_zero {n k : ℕ} (α : Bases n k → ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) (h : (X * X.transpose).det = 0) :
    formEval α X = 0 := by
  rw [Layer5.gram_plucker] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun I _ => sq_nonneg (plucker X I))).mp h
  apply Finset.sum_eq_zero
  intro I _
  rw [sq_eq_zero_iff.mp (hz I (Finset.mem_univ _)), mul_zero]

theorem part_mul_gram {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    part X * (X * X.transpose).det = (formEval (allOnes n k) X)^2 := by
  rw [part_eq_eval_div]
  by_cases h : (X * X.transpose).det = 0
  · rw [eval_zero_of_gram_zero _ X h, h]
    simp
  · exact div_mul_cancel₀ _ h

theorem part_le_sq_comass {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) : part X ≤ c^2 := by
  rw [part_eq_eval_div]
  by_cases h : (X * X.transpose).det = 0
  · simp only [h, div_zero]
    exact sq_nonneg c
  · exact (div_le_iff₀ (lt_of_le_of_ne (gram_nonneg X) (Ne.symm h))).mpr (hc.2.1 X)

theorem part_eq_sq_comass_iff {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X = c^2 ↔ Attains (allOnes n k) c X := by
  rw [part_eq_eval_div, div_eq_iff (Layer5.gram_pos X hX).ne']
  exact ⟨fun h => ⟨hX,h⟩, fun h => h.2⟩

end CyclicPoint.Layer8b
