/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.EvenEigen
import CyclicPoint.Layer6.OddEigen
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma skew_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M)
    (u v : Fin n → ℝ) : dotProduct (M.mulVec u) v = -dotProduct u (M.mulVec v) := by
  rw [dotProduct_comm (M.mulVec u) v, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hM, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma pair_gram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M)
    (c s : Fin n → ℝ) (σ : ℝ) (hc : M.mulVec c = -σ • s) (hs : M.mulVec s = σ • c) :
    (gram M).mulVec c = σ^2 • c ∧ (gram M).mulVec s = σ^2 • s := by
  constructor <;> simp [gram, ← Matrix.mulVec_mulVec, hM, hc, hs,
    Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_smul, pow_two]

lemma symmetric_eigen_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (u v : Fin n → ℝ) (a b : ℝ) (hu : A.mulVec u = a • u) (hv : A.mulVec v = b • v)
    (hab : a ≠ b) : dotProduct u v = 0 := by
  have he : dotProduct (A.mulVec u) v = dotProduct u (A.mulVec v) := by
    rw [dotProduct_comm (A.mulVec u) v, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  rw [hu, hv, smul_dotProduct, dotProduct_smul] at he
  change a * dotProduct u v = b * dotProduct u v at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hab

lemma pair_inner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M)
    (c s : Fin n → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (hc : M.mulVec c = -σ • s) (hs : M.mulVec s = σ • c) :
    dotProduct c s = 0 ∧ dotProduct c c = dotProduct s s := by
  have h1 := skew_dot M hM c c
  have h2 := skew_dot M hM c s
  rw [hc, smul_dotProduct, dotProduct_smul, dotProduct_comm s c] at h1
  rw [hc, smul_dotProduct, hs, dotProduct_smul] at h2
  simp only [smul_eq_mul] at h1 h2
  constructor
  · have he : σ * dotProduct c s = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hσ
  · apply (mul_left_cancel₀ hσ)
    linarith

lemma trig_pair_norm {n : ℕ} (t : Fin n → ℝ)
    (h : dotProduct (fun j => Real.cos (t j)) (fun j => Real.cos (t j)) =
      dotProduct (fun j => Real.sin (t j)) (fun j => Real.sin (t j))) :
    dotProduct (fun j => Real.cos (t j)) (fun j => Real.cos (t j)) = n/2 ∧
    dotProduct (fun j => Real.sin (t j)) (fun j => Real.sin (t j)) = n/2 := by
  have he : dotProduct (fun j => Real.cos (t j)) (fun j => Real.cos (t j)) +
      dotProduct (fun j => Real.sin (t j)) (fun j => Real.sin (t j)) = n := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    calc
      (∑ j, (Real.cos (t j)*Real.cos (t j)+Real.sin (t j)*Real.sin (t j))) = ∑ j : Fin n, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        nlinarith [Real.sin_sq_add_cos_sq (t j)]
      _ = n := by simp
  constructor <;> linarith
lemma normalized_pair_norm {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (hv : dotProduct v v = (n : ℝ)/2) :
    dotProduct (Real.sqrt (2/n) • v) (Real.sqrt (2/n) • v) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, hv]
  change Real.sqrt (2/n) * (Real.sqrt (2/n) * ((n : ℝ)/2)) = 1
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma normalized_zero_norm {n : ℕ} (hn : 0 < n) :
    dotProduct ((1/Real.sqrt n) • (fun j : Fin n => (-1 : ℝ)^j.val))
      ((1/Real.sqrt n) • (fun j : Fin n => (-1 : ℝ)^j.val)) = 1 := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
  have he : dotProduct (fun j : Fin n => (-1 : ℝ)^j.val) (fun j : Fin n => (-1 : ℝ)^j.val) = n := by
    simp [dotProduct, ← mul_pow]
  rw [smul_dotProduct, dotProduct_smul, he]
  change (1/Real.sqrt n) * ((1/Real.sqrt n)*(n : ℝ)) = 1
  field_simp
  exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm

lemma orthonormal_from_pairs {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (lam : ℕ → ℝ)
    (he : ∀ c, A.mulVec (fun j => U j c) = lam (c.val/2) • (fun j => U j c))
    (hd : ∀ c, dotProduct (fun j => U j c) (fun j => U j c) = 1)
    (hp : ∀ c e : Fin d, c.val%2=0 → e.val=c.val+1 →
      dotProduct (fun j => U j c) (fun j => U j e) = 0)
    (hlam : ∀ c e : Fin d, c.val/2 ≠ e.val/2 → lam (c.val/2) ≠ lam (e.val/2)) :
    Orthonormal U := by
  change U.transpose * U = 1
  ext c e
  change dotProduct (fun j => U j c) (fun j => U j e) = (1 : Matrix (Fin d) (Fin d) ℝ) c e
  by_cases hce : c=e
  · subst e
    simpa using hd c
  · rw [Matrix.one_apply_ne hce]
    by_cases hdiv : c.val/2 = e.val/2
    · have hne : c.val ≠ e.val := fun h => hce (Fin.ext h)
      by_cases hc : c.val%2=0
      · apply hp c e hc
        omega
      · rw [dotProduct_comm]
        apply hp e c <;> omega
    · exact symmetric_eigen_dot A hA _ _ _ _ (he c) (he e) (hlam c e hdiv)
end CyclicPoint.Layer6
