/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Roots
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer7
variable {q : ℕ}

lemma skew_two_gram (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.transpose = -B) :
    B.transpose * B = B.det • 1 := by
  have h00 := congrFun (congrFun hB 0) 0
  have h11 := congrFun (congrFun hB 1) 1
  have h01 := congrFun (congrFun hB 0) 1
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h11 h01
  have hz0 : B 0 0 = 0 := by linarith
  have hz1 : B 1 1 = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hz0, hz1, h01]

lemma top_two_eigen (s : Fin q → ℝ) (Q : Matrix (Fin q) (Fin 2) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) :
    ∀ v ∈ columnSpace Q, (gram (weightedSign s)).mulVec v =
      (Q.transpose * weightedSign s * Q).det • v := by
  let M := weightedSign s
  let B := Q.transpose * M * Q
  have hM : M.transpose = -M := Layer2.weightedSkew s
  have hB : B.transpose = -B := skew_compression M hM Q
  have hi : M * Q = Q * B := skew_top_invariant M hM Q hQ
  have hg : gram M * Q = Q * (B.transpose * B) := by
    simp only [gram, hM, hB, Matrix.neg_mul, Matrix.mul_neg]
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]
  rw [skew_two_gram B hB, Matrix.mul_smul, Matrix.mul_one] at hg
  rintro v ⟨w, rfl⟩
  rw [Matrix.mulVec_mulVec, hg, Matrix.smul_mulVec]

lemma frame_column (Q : Matrix (Fin q) (Fin 2) ℝ) (hQ : Orthonormal Q) :
    ∃ v ∈ columnSpace Q, v ≠ 0 := by
  let w : Fin 2 → ℝ := Pi.single 0 1
  refine ⟨Q.mulVec w, ⟨w, rfl⟩, ?_⟩
  intro hz
  have h := congrArg Q.transpose.mulVec hz
  rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  have := congrFun h 0
  norm_num [w] at this

theorem rankTwo_top (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (Q : Matrix (Fin q) (Fin 2) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) :
    0 < (Q.transpose * weightedSign s * Q).det ∧
      (rankTwoPoly (squaredWeights s)).eval (Q.transpose * weightedSign s * Q).det = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (squaredWeights s)).eval t = 0 → t ≤ (Q.transpose * weightedSign s * Q).det := by
  classical
  let L := (Q.transpose * weightedSign s * Q).det
  obtain ⟨I, hI⟩ := Function.ne_iff.mp (plucker_ne_zero Q hQ.2.1)
  have hr := skew_top_compound_rayleigh _ (Layer2.weightedSkew s) Q hQ
  have hbound := hr.2 (Pi.single I 1)
  rw [pg_quadratic_eq_dot, pg_norm_eq_dot] at hbound
  simp only [single_one_dotProduct, Matrix.mulVec_single_one, Pi.single_eq_same, mul_one] at hbound
  have hL : 0 < L := lt_of_lt_of_le (even_principal_positive (by decide : Even 2) (by decide) s hs I) hbound
  obtain ⟨v, hv, hv0⟩ := frame_column Q hQ.2.1
  have hev := top_two_eigen s Q hQ v hv
  refine ⟨hL, (rankTwoPoly_roots s hs L).mpr ⟨hL, v, hv0, hev⟩, ?_⟩
  intro t ht
  obtain ⟨ht0, w, hw0, hew⟩ := (rankTwoPoly_roots s hs t).mp ht
  have hnv : 0 < dotProduct v v := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos _ hv0
  have hnw : 0 < dotProduct w w := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos _ hw0
  rcases eigen_dichotomy _ Q hQ w t hew with hw | hw
  · have hw' := top_two_eigen s Q hQ w hw
    have hh := congrArg (dotProduct w) (hew.symm.trans hw')
    simp only [dotProduct_smul, smul_eq_mul] at hh
    change t ≤ L
    change t * dotProduct w w = L * dotProduct w w at hh
    nlinarith
  · have hh := hQ.2.2.2 v hv w hw hv0 hw0
    simp only [quadratic, hev, hew, dotProduct_smul, smul_eq_mul] at hh
    change t ≤ L
    change t * dotProduct w w * dotProduct v v < L * dotProduct v v * dotProduct w w at hh
    nlinarith [mul_pos hnv hnw]
end CyclicPoint.Layer7
