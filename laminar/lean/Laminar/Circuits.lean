/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Geometry
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

lemma cofactor_annihilates (M : Matrix (Fin (k+2)) (Fin (k+1)) ℝ) (j : Fin (k+1)) :
    ∑ i : Fin (k+2), ((-1 : ℝ) ^ (i : ℕ) * (M.submatrix i.succAbove id).det) * M i j = 0 := by
  let N : Matrix (Fin (k+2)) (Fin (k+2)) ℝ := fun i => Fin.cons (M i j) (M i)
  have hz : N.det = 0 := Matrix.det_zero_of_column_eq ((Fin.succ_ne_zero j).symm)
    (by intro i; simp [N])
  rw [Matrix.det_succ_column_zero] at hz
  simpa [N, Matrix.submatrix, mul_assoc, mul_left_comm, mul_comm] using hz

theorem circuit_relation (X : Config n k) (s : Fin (k + 2) → Fin n) :
    (∑ i, circuitCoeff X s i = 0) ∧ ∑ i, circuitCoeff X s i • X (s i) = 0 := by
  let M : Matrix (Fin (k+2)) (Fin (k+1)) ℝ := fun i => Fin.cons 1 (X (s i))
  constructor
  · simpa [M, circuitCoeff, orient, homog, Matrix.submatrix, Function.comp_def] using
      cofactor_annihilates M 0
  · funext j
    simpa [M, circuitCoeff, orient, homog, Matrix.submatrix, Function.comp_def,
      Finset.sum_apply] using cofactor_annihilates M j.succ

lemma circuit_affine_relation (X : Config n k) (s : Fin (k+2) → Fin n)
    (a : Fin k → ℝ) (b : ℝ) :
    ∑ i, circuitCoeff X s i * (a ⬝ᵥ X (s i) + b) = 0 := by
  obtain ⟨h0, hX⟩ := circuit_relation X s
  have hd := congrArg (fun v => a ⬝ᵥ v) hX
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hd
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, add_zero] using hd

theorem not_separable_of_circuit (X : Config n k) (col : Fin n → Bool) (s : Fin (k + 2) → Fin n)
    (h : (∀ i, (col (s i) = true → 0 < circuitCoeff X s i) ∧ (col (s i) = false → circuitCoeff X s i < 0)) ∨
      (∀ i, (col (s i) = true → circuitCoeff X s i < 0) ∧ (col (s i) = false → 0 < circuitCoeff X s i))) :
    ¬ Separable X col := by
  rintro ⟨a,b,hab⟩
  have hz := circuit_affine_relation X s a b
  rcases h with h | h
  · have hp : 0 < ∑ i, circuitCoeff X s i * (a ⬝ᵥ X (s i) + b) := by
      apply Finset.sum_pos
      · intro i _
        cases hi : col (s i) with
        | false => exact mul_pos_of_neg_of_neg ((h i).2 hi) ((hab (s i)).2 hi)
        | true => exact mul_pos ((h i).1 hi) ((hab (s i)).1 hi)
      · exact Finset.univ_nonempty
    linarith
  · have hp : ∑ i, circuitCoeff X s i * (a ⬝ᵥ X (s i) + b) < 0 := by
      apply Finset.sum_neg
      · intro i _
        cases hi : col (s i) with
        | false => exact mul_neg_of_pos_of_neg ((h i).2 hi) ((hab (s i)).2 hi)
        | true => exact mul_neg_of_neg_of_pos ((h i).1 hi) ((hab (s i)).1 hi)
      · exact Finset.univ_nonempty
    linarith

theorem gp_path_keeps_block (X : ℝ → Config n k) (hX : ContinuousOn X (Set.Icc 0 1))
    (hgp : ∀ t ∈ Set.Icc (0 : ℝ) 1, GeneralPosition (X t)) (col : Fin n → Bool)
    (s : Fin (k + 2) → Fin n) (hs : Function.Injective s)
    (h : (∀ i, (col (s i) = true → 0 < circuitCoeff (X 0) s i) ∧ (col (s i) = false → circuitCoeff (X 0) s i < 0)) ∨
      (∀ i, (col (s i) = true → circuitCoeff (X 0) s i < 0) ∧ (col (s i) = false → 0 < circuitCoeff (X 0) s i))) :
    ¬ Separable (X 1) col := by
  have he (i : Fin (k+2)) : SignType.sign (circuitCoeff (X 1) s i) =
      SignType.sign (circuitCoeff (X 0) s i) := by
    simp only [circuitCoeff, sign_mul,
      gp_path_orient X hX hgp (s ∘ i.succAbove) (hs.comp (Fin.succAbove_right_injective))]
  apply not_separable_of_circuit (X 1) col s
  rcases h with h | h
  · left
    intro i
    constructor
    · intro hi
      exact sign_eq_one_iff.mp ((he i).trans (sign_pos ((h i).1 hi)))
    · intro hi
      exact sign_eq_neg_one_iff.mp ((he i).trans (sign_neg ((h i).2 hi)))
  · right
    intro i
    constructor
    · intro hi
      exact sign_eq_neg_one_iff.mp ((he i).trans (sign_neg ((h i).1 hi)))
    · intro hi
      exact sign_eq_one_iff.mp ((he i).trans (sign_pos ((h i).2 hi)))
end Laminar
