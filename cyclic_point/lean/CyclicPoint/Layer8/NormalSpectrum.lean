/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.PairSpectrum
import CyclicPoint.Layer8.Normal
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma normal_complex_frame {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) :
    hermitianize A * (complexify U * pairEigenframe n) =
      (complexify U * pairEigenframe n) *
        Matrix.diagonal (fun j => (pairSpectrum n σ j : ℂ)) := by
  have hc := congrArg complexify hU.2.1
  simp only [complexify_mul] at hc
  have he : hermitianize A * complexify U = complexify U * hermitianize (Layer3.pairBlock n σ) := by
    simp only [hermitianize,Matrix.smul_mul,Matrix.mul_smul,hc]
  rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,pairEigenframe_eigen,Matrix.mul_assoc]

lemma normal_topEig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ) (hU : SkewNormalForm A U σ)
    (j : Fin n) : topEig (hermitianize_isHermitian A hA) j.val = pairSpectrum n σ j := by
  apply topEig_of_sorted_frame _ _ (complexify U * pairEigenframe n) _ _
    (pairSpectrum_antitone σ hU.2.2.1 hU.2.2.2) (normal_complex_frame A U σ hU) j
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (complexify U)ᴴ,complexify_frame U hU.1,Matrix.one_mul,
    pairEigenframe_unitary]

lemma normal_topEig_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ) (hU : SkewNormalForm A U σ)
    (j : ℕ) (hj : j<n/2) : topEig (hermitianize_isHermitian A hA) j = σ j := by
  have h := normal_topEig A hA U σ hU ⟨j,by omega⟩
  simpa [pairSpectrum,hj] using h

end CyclicPoint.Layer8
