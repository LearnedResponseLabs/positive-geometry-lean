/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.AttainingFamilies
import CyclicPoint.Layer8.EigenSupport
import CyclicPoint.Layer8.TwoFamilies
import CyclicPoint.Layer8.PlaneIdentification
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma orthonormal_attaining_plane {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm1 : 1≤m) (hm : 2*m≤n)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1))
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (hQ : Orthonormal Q)
    (ha : (formEval (powerForm A m) Q.transpose)^2=(∏ a ∈ Finset.range m, σ a)^2) :
    SamePlane Q.transpose (firstColumns U hm).transpose := by
  obtain ⟨X,Y,hX,hY,hHX,hHY⟩ := attaining_two_families A hA U σ hU hm1 hm hg Q hQ ha
  have hs := gap_selected_positive σ hm1 hm hU.2.2.1 hU.2.2.2 hg
  have horth := hermitian_eigenframes_orthogonal (hermitianize A) (hermitianize_isHermitian A hA)
    (complexify Q*X) (complexify Q*Y) (fun a => σ a.val) (fun a => -σ a.val)
    hHX (by simpa only [Complex.ofReal_neg] using hHY)
    (fun a b => by have := hs a.val a.isLt; have := hs b.val b.isLt; linarith)
  have hXY : Xᴴ*Y=0 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc] at horth
    rw [← Matrix.mul_assoc (complexify Q)ᴴ (complexify Q),complexify_frame Q hQ,Matrix.one_mul] at horth
    exact horth
  have hcomplete := two_families_complete X Y hX hY hXY
  apply tail_zero_samePlane U hU.1 hm Q hQ
  intro i hi a
  have hx (b : Fin m) : (((complexify U)ᴴ*complexify Q)*X) i b=0 := by
    rw [Matrix.mul_assoc]
    apply normal_eigen_tail A U σ hU hm1 hm hg (complexify Q*X) (fun b => σ b.val) hHX
      (fun b => ⟨b,abs_of_pos (hs b.val b.isLt)⟩) i hi b
  have hy (b : Fin m) : (((complexify U)ᴴ*complexify Q)*Y) i b=0 := by
    rw [Matrix.mul_assoc]
    apply normal_eigen_tail A U σ hU hm1 hm hg (complexify Q*Y) (fun b => -σ b.val)
      (by simpa only [Complex.ofReal_neg] using hHY)
      (fun b => ⟨b,by rw [abs_neg,abs_of_pos (hs b.val b.isLt)]⟩) i hi b
  have hz := two_families_row_zero ((complexify U)ᴴ*complexify Q) X Y hcomplete i hx hy a
  rw [← complexify_transpose,← complexify_mul] at hz
  exact Complex.ofReal_injective (by simpa only [complexify,Matrix.map_apply,Complex.ofReal_zero] using hz)

theorem wirtinger_rigid {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin N) (Fin N) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm1 : 1≤m) (hm : 2*m≤N)
    (hgap : (if m<N/2 then σ m else 0)<σ (m-1))
    (Z : Matrix (Fin (2*m)) (Fin N) ℝ) :
    Attains (powerForm A m) (∏ a ∈ Finset.range m, σ a) Z ↔
      SamePlane Z (firstColumns U hm).transpose := by
  constructor
  · intro ha
    obtain ⟨Q,R,hQ,hR,he⟩ := normalize_rows Z ha.1
    rw [he] at ha ⊢
    have hval := attains_normalize A _ Q R hQ hR ha
    have hplane := orthonormal_attaining_plane A hA U σ hU hm1 hm hgap Q hQ hval
    exact (Layer5.samePlane_rowChange Q.transpose R hR).trans hplane
  · intro h
    exact attains_of_samePlane _ _ Z _ (firstColumns_attains A hA U σ hU hm) h

end CyclicPoint.Layer8
