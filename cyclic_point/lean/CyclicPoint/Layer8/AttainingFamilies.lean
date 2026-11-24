/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.EqualityValues
import CyclicPoint.Layer8.Equality
import CyclicPoint.Layer8.Conjugation
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

/-- Apply PP-3a to both signs of the complexified skew operator. -/
lemma attaining_two_families {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm1 : 1≤m) (hm : 2*m≤n)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1))
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (hQ : Orthonormal Q)
    (ha : (formEval (powerForm A m) Q.transpose)^2=(∏ a ∈ Finset.range m, σ a)^2) :
    ∃ X Y : Matrix (Fin (2*m)) (Fin m) ℂ,
      Xᴴ*X=1 ∧ Yᴴ*Y=1 ∧
      hermitianize A*(complexify Q*X)=(complexify Q*X)*Matrix.diagonal (fun j => (σ j.val : ℂ)) ∧
      hermitianize A*(complexify Q*Y)=(complexify Q*Y)*Matrix.diagonal (fun j => (-σ j.val : ℂ)) := by
  let hH := hermitianize_isHermitian A hA
  have hB := skew_compression A hA Q
  obtain ⟨V,τ,hV⟩ := skewNormalForm_exists _ hB
  have hvalues := attaining_pair_values A hA U σ hU hm1 hm hg Q hQ V τ hV ha
  have hc := hermitianize_compression A Q
  have hK : ((complexify Q)ᴴ*hermitianize A*complexify Q).IsHermitian := by
    rw [hc]; exact hermitianize_isHermitian _ hB
  have htop (j : ℕ) (hj : j<m) : topEig hH j=σ j :=
    normal_topEig_pair A hA U σ hU j (by omega)
  have hctop (j : ℕ) (hj : j<m) : topEig hK j=σ j := by
    have hv := normal_topEig_pair _ hB V τ hV j (by omega)
    rw [hvalues j hj] at hv
    simpa only [hc] using hv
  obtain ⟨X,hX,hHX⟩ := interlacing_equality (hermitianize A) hH (complexify Q)
    (complexify_frame Q hQ) hK (by omega : m≤2*m) (fun j hj => (hctop j hj).trans (htop j hj).symm)
  have hcn : (complexify Q)ᴴ*(-hermitianize A)*complexify Q = -hermitianize (Q.transpose*A*Q) := by
    simp only [Matrix.mul_neg,Matrix.neg_mul,hc]
  have hKn : ((complexify Q)ᴴ*(-hermitianize A)*complexify Q).IsHermitian := by
    rw [hcn]; exact (hermitianize_isHermitian _ hB).neg
  have hntop (j : ℕ) (hj : j<m) : topEig hH.neg j=σ j := by
    rw [neg_hermitianize_topEig A hA ⟨j,by omega⟩]
    exact htop j hj
  have hcntop (j : ℕ) (hj : j<m) : topEig hKn j=σ j := by
    have hv := neg_hermitianize_topEig (Q.transpose*A*Q) hB ⟨j,by omega⟩
    rw [normal_topEig_pair _ hB V τ hV j (by omega),hvalues j hj] at hv
    simpa only [hcn] using hv
  obtain ⟨Y,hY,hHY⟩ := interlacing_equality (-hermitianize A) hH.neg (complexify Q)
    (complexify_frame Q hQ) hKn (by omega : m≤2*m) (fun j hj => (hcntop j hj).trans (hntop j hj).symm)
  refine ⟨X,Y,hX,hY,?_,?_⟩
  · simpa only [htop _ (Fin.isLt _)] using hHX
  · have hh := congrArg Neg.neg hHY
    simpa only [Matrix.neg_mul,neg_neg,htop _ (Fin.isLt _),hntop _ (Fin.isLt _),
      ← Matrix.mul_neg,← Matrix.diagonal_neg,Complex.ofReal_neg] using hh

end CyclicPoint.Layer8
