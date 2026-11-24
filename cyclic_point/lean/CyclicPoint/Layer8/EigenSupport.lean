/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.EqualityValues
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma spectral_eigen_support {n r : ℕ} (H F : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) (hF : Fᴴ*F=1)
    (hHF : H*F=F*Matrix.diagonal (fun i => (d i : ℂ)))
    (X : Matrix (Fin n) (Fin r) ℂ) (ell : Fin r → ℝ)
    (hX : H*X=X*Matrix.diagonal (fun a => (ell a : ℂ)))
    (i : Fin n) (a : Fin r) (hne : d i ≠ ell a) : (Fᴴ*X) i a=0 := by
  have hFt : F*Fᴴ=1 := mul_eq_one_comm.mp hF
  have he : Fᴴ*H=Matrix.diagonal (fun i => (d i : ℂ))*Fᴴ := by
    calc
      _ = Fᴴ*(H*F)*Fᴴ := by simp only [Matrix.mul_assoc,hFt,Matrix.mul_one]
      _ = _ := by rw [hHF,← Matrix.mul_assoc Fᴴ F,hF,Matrix.one_mul]
  have heq := congrArg (fun M => Fᴴ*M) hX
  rw [← Matrix.mul_assoc Fᴴ H X,he,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ X] at heq
  have h := congrFun (congrFun heq i) a
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  have hh : ((d i : ℂ)-(ell a : ℂ))*(Fᴴ*X) i a=0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

lemma pairEigenvector_tail {n m : ℕ} (hm : 2*m ≤ n) (i j : Fin n)
    (hi : 2*m ≤ i.val) (hj : j.val<m ∨ n-m ≤ j.val) : pairEigenvector j i=0 := by
  have hilt := i.isLt
  have hjlt := j.isLt
  have hz (a : Fin (n/2)) (ha : a.val<m) (ε : ℝ) : pairVector a ε i=0 := by
    have he : i ≠ pairEven a := by intro h; have := congrArg Fin.val h; dsimp [pairEven] at *; omega
    have ho : i ≠ pairOdd a := by intro h; have := congrArg Fin.val h; dsimp [pairOdd] at *; omega
    simp [pairVector,Pi.single_apply,he,ho]
  rcases hj with hj | hj
  · rw [pairEigenvector,dif_pos (by omega)]
    exact hz _ hj _
  · rw [pairEigenvector,dif_neg (by omega),dif_pos (by omega)]
    exact hz _ (by change n-1-j.val < m; omega) _

lemma pairSpectrum_middle_abs {n m : ℕ} (σ : ℕ → ℝ) (hm1 : 1 ≤ m) (hm : 2*m ≤ n)
    (hs : ∀ a, a<n/2 → 0 ≤ σ a) (ho : ∀ a b, a ≤ b → b<n/2 → σ b ≤ σ a)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1))
    (i : Fin n) (hi : m ≤ i.val) (hi' : i.val<n-m) (a : Fin m) :
    |pairSpectrum n σ i| < σ a.val := by
  have hailt := a.isLt
  have hilt := i.isLt
  have hsel := ho a.val (m-1) (by omega) (by omega)
  have hpos := gap_selected_positive σ hm1 hm hs ho hg a.val a.isLt
  unfold pairSpectrum
  split_ifs with hp hn
  · rw [abs_of_nonneg (hs i.val hp)]
    have hmm : m<n/2 := by omega
    have hh := ho m i.val hi hp
    simp only [if_pos hmm] at hg
    linarith
  · rw [abs_neg,abs_of_nonneg (hs (n-1-i.val) (by omega))]
    have hmm : m<n/2 := by omega
    have hh := ho m (n-1-i.val) (by omega) (by omega)
    simp only [if_pos hmm] at hg
    linarith
  · simpa using hpos

lemma normal_eigen_tail {n m r : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm1 : 1 ≤ m) (hm : 2*m ≤ n)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1))
    (X : Matrix (Fin n) (Fin r) ℂ) (ell : Fin r → ℝ)
    (hX : hermitianize A*X=X*Matrix.diagonal (fun a => (ell a : ℂ)))
    (hl : ∀ a, ∃ b : Fin m, |ell a|=σ b.val)
    (i : Fin n) (hi : 2*m ≤ i.val) (a : Fin r) : ((complexify U)ᴴ*X) i a=0 := by
  let F := complexify U*pairEigenframe n
  have hu := complexify_frame U hU.1
  have hut : complexify U*(complexify U)ᴴ=1 := mul_eq_one_comm.mp hu
  have hf : Fᴴ*F=1 := by
    simp only [F,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (complexify U)ᴴ,hu,Matrix.one_mul,pairEigenframe_unitary]
  have hback : (complexify U)ᴴ*X=pairEigenframe n*(Fᴴ*X) := by
    have hv : pairEigenframe n*(pairEigenframe n)ᴴ=1 := mul_eq_one_comm.mp (pairEigenframe_unitary n)
    simp only [F,Matrix.conjTranspose_mul]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]
  rw [hback,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val<m ∨ n-m ≤ j.val
  · change pairEigenvector j i * _=0
    rw [pairEigenvector_tail hm i j hi hj,zero_mul]
  · have hz : (Fᴴ*X) j a=0 := by
      apply spectral_eigen_support (hermitianize A) F (pairSpectrum n σ) hf
        (normal_complex_frame A U σ hU) X ell hX j a
      obtain ⟨b,hb⟩ := hl a
      have hh := pairSpectrum_middle_abs σ hm1 hm hU.2.2.1 hU.2.2.2 hg j
        (by omega) (by omega) b
      intro he
      rw [he,hb] at hh
      exact (lt_irrefl _ hh)
    rw [hz,mul_zero]

end CyclicPoint.Layer8
