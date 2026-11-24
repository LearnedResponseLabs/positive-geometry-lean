/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Kernel
import CyclicPoint.Layer3.Compound
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

theorem skew_top_invariant {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) :
    M * Q = Q * (Q.transpose * M * Q) := by
  have hc : gram M * M = M * gram M := by
    simp [gram, hM, Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using commuting_preserves_top (gram M) M Q hQ hc

theorem skew_compression {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (Q : Matrix (Fin n) (Fin r) ℝ) :
    (Q.transpose * M * Q).transpose = -(Q.transpose * M * Q) := by
  simp [Matrix.transpose_mul, hM, Matrix.mul_assoc]

theorem invariant_gram_det {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Orthonormal Q) (hInv : M * Q = Q * B) :
    B.det ^ 2 = (Q.transpose * gram M * Q).det := by
  have h : Q.transpose * gram M * Q = B.transpose * B := by
    calc
      Q.transpose * gram M * Q = (M * Q).transpose * (M * Q) := by
        simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Q * B).transpose * (Q * B) := by rw [hInv]
      _ = B.transpose * (Q.transpose * Q) * B := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.transpose * B := by rw [hQ, Matrix.mul_one]
  rw [h, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem plucker_unit {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) : dotProduct (pluckerOf Q) (pluckerOf Q) = 1 := by
  have h := gramPlucker Q
  rw [hQ, Matrix.det_one] at h
  simpa only [dotProduct, pow_two] using h.symm

lemma skew_quadratic_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (x : Fin n → ℝ) : dotProduct x (M.mulVec x) = 0 := by
  have h : dotProduct x (M.mulVec x) = -dotProduct x (M.mulVec x) := by
    calc
      dotProduct x (M.mulVec x) = dotProduct (M.transpose.mulVec x) x := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = -dotProduct (M.mulVec x) x := by rw [hM, Matrix.neg_mulVec, neg_dotProduct]
      _ = -dotProduct x (M.mulVec x) := by rw [dotProduct_comm]
  linarith

theorem skew_det_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) : 0 ≤ M.det := by
  classical
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (1-t) • 1 + t • M
  have hz : ∀ t : ℝ, t < 1 → (F t).det ≠ 0 := by
    intro t ht
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have hh : (F t).mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hdot := congrArg (dotProduct (x-y)) hh
    have hq : (1-t) * dotProduct (x-y) (x-y) = 0 := by
      simpa [F, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, skew_quadratic_zero M hM] using hdot
    have hn : dotProduct (x-y) (x-y) = 0 := (mul_eq_zero.mp hq).resolve_left (by linarith)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hn)
  have hc : Continuous (fun t => (F t).det) := by
    apply Continuous.matrix_det
    exact (continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)
  by_contra hn
  have hn' : M.det < 0 := lt_of_not_ge hn
  obtain ⟨t, ht, hdet⟩ := intermediate_value_Ico' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioc ((F 1).det) ((F 0).det) by simp [F, hn'])
  exact hz t ht.2 hdet

theorem fullFrame_sign {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Orthonormal Q) : OneStrictSign Q := by
  classical
  obtain ⟨I, hI⟩ := Function.ne_iff.mp (plucker_ne_zero Q hQ)
  have hI' : pluckerOf Q I ≠ 0 := hI
  rcases lt_or_gt_of_ne hI' with hn | hp
  · right
    intro J
    simpa only [Layer1.endpointVertices J I (Or.inr rfl)] using hn
  · left
    intro J
    simpa only [Layer1.endpointVertices J I (Or.inr rfl)] using hp

theorem fullFrame_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    IsTopEigenspace A (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨hA, ?_, ⟨A, by simp⟩, ?_⟩
  · simp [Orthonormal]
  · intro y hy x hx hy0 hx0
    have hz : dotProduct x x = 0 := hx x ⟨x, Matrix.one_mulVec x⟩
    exact (hx0 (dotProduct_self_eq_zero.mp hz)).elim

theorem lineFrame_orthonormal {n r : ℕ} (g : Fin n → ℝ) (hg : g ≠ 0)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : Orthonormal Q) (hperp : columnsPerp g Q) :
    Orthonormal (lineFrame g Q) := by
  have hn : 0 < Layer1.normSq g := by
    change 0 < dotProduct g g
    rw [dot_self_eq_pg]
    exact PG.LinearAlgebra.normSq_pos g hg
  have hs : Real.sqrt (Layer1.normSq g) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
  unfold Orthonormal
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change (∑ x, (g x / Real.sqrt (Layer1.normSq g)) *
        (g x / Real.sqrt (Layer1.normSq g))) = 1
    simp_rw [div_mul_div_comm, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← pow_two, Real.sq_sqrt hn.le]
    exact mul_inv_cancel₀ (ne_of_gt hn)
  · change (∑ x, (g x / Real.sqrt (Layer1.normSq g)) * Q x j) = 0
    simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
    rw [← Finset.sum_mul, hperp j, zero_mul]
  · change (∑ x, Q x i * (g x / Real.sqrt (Layer1.normSq g))) = 0
    simp_rw [← mul_div_assoc, div_eq_mul_inv]
    have hh : (∑ x, Q x i * g x) = 0 := by simpa only [mul_comm] using hperp i
    rw [← Finset.sum_mul, hh, zero_mul]
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, lineFrame, Matrix.one_apply] using
      congrFun (congrFun hQ i) j

end CyclicPoint.Layer3
