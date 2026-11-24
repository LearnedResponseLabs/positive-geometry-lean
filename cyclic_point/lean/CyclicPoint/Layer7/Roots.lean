/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Gram
noncomputable section
open scoped BigOperators
open Polynomial CyclicPoint.Layer3
namespace CyclicPoint.Layer7
variable {q : ℕ}

lemma esymm_pos (d : Fin q → ℝ) (hd : ∀ a, 0 < d a) (j : ℕ) (hj : j ≤ q) :
    0 < esymm d j := by
  classical
  apply Finset.sum_pos
  · intro J hJ
    exact Finset.prod_pos (fun a _ => hd a)
  · apply Finset.powersetCard_nonempty.mpr
    simpa using hj

lemma rankTwoPoly_eval_zero (d : Fin q → ℝ) :
    (rankTwoPoly d).eval 0 = (-1 : ℝ)^(q/2) * esymm d (2*(q/2)) := by
  classical
  unfold rankTwoPoly
  rw [eval_finsetSum, Finset.sum_eq_single (2*(q/2))]
  · have he : (q-2*(q/2))/2 = 0 := by omega
    simp [he]
  · intro j hj hjne
    by_cases he : j % 2 = 0
    · have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
      have hex : (q-j)/2 ≠ 0 := by omega
      simp [he, hex]
    · simp [he]
  · intro h
    have he : 2*(q/2) < q+1 := by omega
    exact (h (Finset.mem_range.mpr he)).elim

lemma rankTwoPoly_zero_ne (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) :
    (rankTwoPoly (squaredWeights s)).eval 0 ≠ 0 := by
  rw [rankTwoPoly_eval_zero]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  exact ne_of_gt (esymm_pos _ (fun a => sq_pos_of_pos (hs a)) _ (by omega))

lemma charpoly_root_iff (A : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) :
    A.charpoly.eval t = 0 ↔ ∃ v : Fin q → ℝ, v ≠ 0 ∧ A.mulVec v = t • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  apply exists_congr
  intro v
  have hscalar : (Matrix.scalar (Fin q) t).mulVec v = t • v := by
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal]
  rw [Matrix.sub_mulVec, hscalar]
  simp only [sub_eq_zero, eq_comm]

lemma gram_eigen_nonneg (M : Matrix (Fin q) (Fin q) ℝ) (t : ℝ)
    (v : Fin q → ℝ) (hv : v ≠ 0) (he : (gram M).mulVec v = t • v) : 0 ≤ t := by
  have hnorm : 0 < dotProduct v v := by
    rw [← pg_norm_eq_dot]
    exact PG.LinearAlgebra.normSq_pos _ hv
  have h : 0 ≤ dotProduct v ((gram M).mulVec v) := by
    rw [gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← pg_norm_eq_dot]
    exact PG.LinearAlgebra.normSq_nonneg _
  rw [he, dotProduct_smul, smul_eq_mul] at h
  nlinarith

theorem rankTwoPoly_roots (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (t : ℝ) :
    (rankTwoPoly (squaredWeights s)).eval t = 0 ↔
      0 < t ∧ ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (weightedSign s)).mulVec v = t • v := by
  have hc : (gram (weightedSign s)).charpoly.eval t =
      t^(q%2) * ((rankTwoPoly (squaredWeights s)).eval t)^2 := by
    rw [charpoly_gram]; simp
  constructor
  · intro ht
    have he : ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (weightedSign s)).mulVec v = t • v := by
      apply (charpoly_root_iff _ _).mp
      rw [hc, ht]; ring
    obtain ⟨v, hv, hev⟩ := he
    have hnonneg := gram_eigen_nonneg _ t v hv hev
    have htne : t ≠ 0 := by rintro rfl; exact rankTwoPoly_zero_ne s hs ht
    exact ⟨lt_of_le_of_ne hnonneg (Ne.symm htne), v, hv, hev⟩
  · rintro ⟨ht, he⟩
    have hz := (charpoly_root_iff _ _).mpr he
    rw [hc] at hz
    exact (sq_eq_zero_iff).mp (mul_eq_zero.mp hz |>.resolve_left (pow_ne_zero _ (ne_of_gt ht)))
end CyclicPoint.Layer7
