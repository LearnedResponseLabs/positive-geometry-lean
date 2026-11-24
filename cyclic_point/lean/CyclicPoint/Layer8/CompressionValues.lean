/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.NormalSpectrum
import CyclicPoint.Layer8.PairValues
import CyclicPoint.Layer8.Normalize
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma skew_compression {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (Q : Matrix (Fin n) (Fin r) ℝ) :
    (Q.transpose*A*Q).transpose = -(Q.transpose*A*Q) := by
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hA,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc]

lemma normal_det {m : ℕ} (A U : Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (σ : ℕ → ℝ) (hU : SkewNormalForm A U σ) : A.det = (∏ a ∈ Finset.range m, σ a)^2 := by
  have hu : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU.1
    simpa only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using h
  have hu0 : U.det ≠ 0 := by intro h; simp [h] at hu
  have h := congrArg Matrix.det hU.2.1
  simp only [Matrix.det_mul] at h
  have hdet : A.det = (pairBlock (2*m) σ).det := by
    apply mul_right_cancel₀ hu0
    simpa only [mul_comm] using h
  rw [hdet,pairBlock_det,Finset.prod_pow]

lemma compression_pair_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm : 2*m≤n)
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (hQ : Orthonormal Q)
    (V : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (τ : ℕ → ℝ)
    (hV : SkewNormalForm (Q.transpose*A*Q) V τ) (j : ℕ) (hj : j<m) : τ j ≤ σ j := by
  have hK := skew_compression A hA Q
  have hc := hermitianize_compression A Q
  have hH := hermitianize_isHermitian A hA
  have hHerm : ((complexify Q)ᴴ * hermitianize A * complexify Q).IsHermitian := by
    rw [hc]; exact hermitianize_isHermitian _ hK
  have h := compression_interlacing (hermitianize A) hH (complexify Q)
    (complexify_frame Q hQ) hHerm j (by omega)
  rw [normal_topEig_pair A hA U σ hU j (by omega)] at h
  have hv := normal_topEig_pair _ hK V τ hV j (by omega)
  have hh : topEig (hermitianize_isHermitian _ hK) j ≤ σ j := by simpa only [hc] using h
  simpa only [hv] using hh

lemma orthonormal_wirtinger_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm : 2*m≤n)
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (hQ : Orthonormal Q) :
    (formEval (powerForm A m) Q.transpose)^2 ≤ (∏ a ∈ Finset.range m, σ a)^2 := by
  obtain ⟨V,τ,hV⟩ := skewNormalForm_exists _ (skew_compression A hA Q)
  rw [powerForm_eval_sq A hA,Matrix.transpose_transpose,normal_det _ V τ hV]
  have hp : (∏ a ∈ Finset.range m, τ a) ≤ ∏ a ∈ Finset.range m, σ a := by
    apply Finset.prod_le_prod
    · intro a ha; exact hV.2.2.1 a (by simpa using Finset.mem_range.mp ha)
    · intro a ha; exact compression_pair_bound A hA U σ hU hm Q hQ V τ hV a (Finset.mem_range.mp ha)
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun a ha => hV.2.2.1 a (by simpa using Finset.mem_range.mp ha))) hp 2

end CyclicPoint.Layer8
