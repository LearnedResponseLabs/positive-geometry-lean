/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Gram
noncomputable section
open scoped BigOperators
open Polynomial CyclicPoint.Layer3 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {q : ℕ}

lemma oddRootPoly_eval_zero (d : Fin q → ℝ) (hq : 1 ≤ q) :
    (oddRootPoly d).eval 0 = (-1 : ℝ)^((q-1)/2) *
      (esymm d (2*((q-1)/2)+1) / esymm d 1) := by
  classical
  unfold oddRootPoly
  rw [eval_finsetSum, Finset.sum_eq_single (2*((q-1)/2))]
  · have he : (q-1-2*((q-1)/2))/2 = 0 := by omega
    simp [he]
  · intro j hj hjne
    by_cases he : j % 2 = 0
    · have hjq : j < q := Finset.mem_range.mp hj
      have hex : (q-1-j)/2 ≠ 0 := by omega
      simp [he, hex]
    · simp [he]
  · intro h
    have he : 2*((q-1)/2) < q := by omega
    exact (h (Finset.mem_range.mpr he)).elim

lemma oddRootPoly_zero_ne (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) :
    (oddRootPoly (squaredWeights s)).eval 0 ≠ 0 := by
  rw [oddRootPoly_eval_zero _ hq]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  apply div_ne_zero
  · exact ne_of_gt (esymm_pos _ (fun a => sq_pos_of_pos (hs a)) _ (by omega))
  · exact ne_of_gt (esymm_pos _ (fun a => sq_pos_of_pos (hs a)) _ hq)

lemma oddRootPoly_roots (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 1 ≤ q) (t : ℝ) :
    (oddRootPoly (squaredWeights s)).eval t = 0 ↔
      0 < t ∧ ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (compressed s)).mulVec v = t • v := by
  have hc : (gram (compressed s)).charpoly.eval t =
      t^(2-q%2) * ((oddRootPoly (squaredWeights s)).eval t)^2 := by
    rw [charpoly_gram_compressed s hs hq]; simp
  constructor
  · intro ht
    have hev : ∃ v : Fin q → ℝ, v ≠ 0 ∧ (gram (compressed s)).mulVec v = t • v := by
      apply (charpoly_root_iff _ _).mp
      rw [hc, ht]; ring
    obtain ⟨v, hv, he⟩ := hev
    have hn := gram_eigen_nonneg (compressed s) t v hv he
    have hz : t ≠ 0 := by intro hz; subst t; exact oddRootPoly_zero_ne s hs hq ht
    exact ⟨lt_of_le_of_ne hn (Ne.symm hz), v, hv, he⟩
  · rintro ⟨ht, hev⟩
    have hz := (charpoly_root_iff _ _).mpr hev
    rw [hc] at hz
    exact sq_eq_zero_iff.mp (mul_eq_zero.mp hz |>.resolve_left (pow_ne_zero _ (ne_of_gt ht)))

lemma skew_top_two_eigen (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.transpose = -M)
    (Q : Matrix (Fin q) (Fin 2) ℝ) (hQ : IsTopEigenspace (gram M) Q) :
    ∀ v ∈ columnSpace Q, (gram M).mulVec v = (Q.transpose * M * Q).det • v := by
  let B := Q.transpose * M * Q
  have hB : B.transpose = -B := skew_compression M hM Q
  have hi : M * Q = Q * B := skew_top_invariant M hM Q hQ
  have hg : gram M * Q = Q * (B.transpose * B) := by
    simp only [gram, hM, hB, Matrix.neg_mul, Matrix.mul_neg]
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]
  rw [skew_two_gram B hB, Matrix.mul_smul, Matrix.mul_one] at hg
  rintro v ⟨w, rfl⟩
  rw [Matrix.mulVec_mulVec, hg, Matrix.smul_mulVec]

lemma oddRoot_top (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hq : 3 ≤ q)
    (Q : Matrix (Fin q) (Fin 2) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q) :
    0 < (Q.transpose * compressed s * Q).det ∧
      (oddRootPoly (squaredWeights s)).eval (Q.transpose * compressed s * Q).det = 0 ∧
      ∀ t : ℝ, (oddRootPoly (squaredWeights s)).eval t = 0 → t ≤ (Q.transpose * compressed s * Q).det := by
  let L := (Q.transpose * compressed s * Q).det
  obtain ⟨v, hv, hv0⟩ := frame_column Q hQ.2.1
  have hev := skew_top_two_eigen _ (compressed_skew s) Q hQ v hv
  have hnv : 0 < dotProduct v v := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos _ hv0
  have hL : 0 < L := by
    obtain ⟨w, hw, hw0⟩ := nonzero_perpendicular Q hQ.2.1 (by omega)
    have hh := hQ.2.2.2 v hv w hw hv0 hw0
    have hn : 0 ≤ quadratic (gram (compressed s)) w := by
      rw [gram_quadratic, dot_self_eq_pg]
      exact PG.LinearAlgebra.normSq_nonneg _
    have hnw : 0 ≤ dotProduct w w := by rw [dot_self_eq_pg]; exact PG.LinearAlgebra.normSq_nonneg _
    have hy : quadratic (gram (compressed s)) v = L * dotProduct v v := by
      simp only [quadratic, hev, dotProduct_smul, smul_eq_mul]; rfl
    rw [hy] at hh
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hnv.le) hnw
    have := mul_nonneg hn hnv.le
    linarith
  refine ⟨hL, (oddRootPoly_roots s hs (by omega) L).mpr ⟨hL, v, hv0, hev⟩, ?_⟩
  intro t ht
  obtain ⟨_, w, hw0, hew⟩ := (oddRootPoly_roots s hs (by omega) t).mp ht
  have hnw : 0 < dotProduct w w := by rw [← pg_norm_eq_dot]; exact PG.LinearAlgebra.normSq_pos _ hw0
  rcases eigen_dichotomy _ Q hQ w t hew with hw | hw
  · have hw' := skew_top_two_eigen _ (compressed_skew s) Q hQ w hw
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
end CyclicPoint.AllRank
