/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.EvenValue
import CyclicPoint.Layer8b.WedgeScale
import CyclicPoint.Layer8b.WedgePower
import CyclicPoint.Layer8b.PerpComass
import CyclicPoint.Layer6.OddOrtho
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {m : ℕ}

lemma ones_ne_zero (n : ℕ) (hn : 1≤n) : Layer6.ones n ≠ 0 := by
  intro h
  have hh := congrFun h ⟨0,by omega⟩
  simpa [Layer6.ones] using hh

lemma odd_projection (n : ℕ) (hn : 1≤n) :
    Layer6.oddFourier n * (Layer6.oddFourier n).transpose =
      perpProj ((Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n))⁻¹ • Layer6.ones n) := by
  let F := lineFrame (Layer6.ones n) (Layer6.oddFourier n)
  have hF : F.transpose*F=1 := (Layer6.oddFourier_frame n hn).1
  have hf : F*F.transpose=1 :=
    (Matrix.mul_eq_one_comm_of_equiv (finCongr (show n-1+1=n by omega))).mp hF
  ext i j
  have h := congrFun (congrFun hf i) j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,F,lineFrame,
    Fin.cons_zero,Fin.cons_succ,Matrix.one_apply] at h
  simp only [perpProj,Matrix.sub_apply,Matrix.one_apply,Matrix.vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  change (∑ x, Layer6.oddFourier n i x * Layer6.oddFourier n j x) = _
  simp only [Layer1.normSq, dotProduct, div_eq_mul_inv] at h
  simp only [dotProduct]
  nlinarith [h]

lemma odd_residual_comass (n : ℕ) (hm : 2*m+1≤n) :
    IsComassPerp (Layer6.ones n)
      (powerForm (compressed (Layer6.ones n)) m)
      (∏ r ∈ Finset.range m, Layer6.oddPairs n r) := by
  let S := Layer6.oddFourier n
  let u := (Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n))⁻¹ • Layer6.ones n
  have hS : S.transpose*S=1 := Layer6.oddFourier_orthonormal n
  have hM : weightedSign (Layer6.ones n)=signMatrix n := by
    ext i j
    simp [weightedSign,Matrix.diagonal_mul,Matrix.mul_diagonal,Layer6.ones]
  have hA : (compressed (Layer6.ones n)).transpose= -compressed (Layer6.ones n) := by
    rw [compressed,← perpProj_normalized,hM]
    exact projected_skew u _ (Layer4.signMatrix_isAlt n).1
  have he : S.transpose*compressed (Layer6.ones n)*S=pairBlock (n-1) (Layer6.oddPairs n) := by
    rw [Matrix.mul_assoc,Layer6.oddFourier_eigen,← Matrix.mul_assoc,hS,Matrix.one_mul]
  have hB : (pairBlock (n-1) (Layer6.oddPairs n)).transpose= -pairBlock (n-1) (Layer6.oddPairs n) := by
    rw [← he]
    simp [Matrix.transpose_mul,hA,Matrix.mul_assoc]
  have hn : SkewNormalForm (pairBlock (n-1) (Layer6.oddPairs n)) 1 (Layer6.oddPairs n) := by
    refine ⟨by simp [Layer3.Orthonormal],by simp,?_,?_⟩
    · intro a ha
      exact ((Layer6.oddPairs_order n).1 a ha).le
    · intro a b hab hb
      rcases hab.eq_or_lt with rfl | hab
      · exact le_rfl
      · exact ((Layer6.oddPairs_order n).2 a b hab hb).le
  have hc := (wirtinger_value _ hB 1 _ hn (by omega : 2*m≤n-1)).1
  have hpb : pullback (powerForm (compressed (Layer6.ones n)) m) S =
      powerForm (pairBlock (n-1) (Layer6.oddPairs n)) m := by
    rw [pullback_powerForm _ hA,he]
  have hp : S.transpose.mulVec u=0 := by
    rw [Matrix.mulVec_smul]
    have hh : S.transpose.mulVec (Layer6.ones n)=0 := by
      ext i
      simpa [S,Matrix.mulVec,Matrix.transpose_apply,dotProduct,mul_comm] using Layer6.oddFourier_perp n i
    rw [hh,smul_zero]
  have hr := comassPerp_of_frame u S hS (odd_projection n (by omega)) hp
    (powerForm (compressed (Layer6.ones n)) m) _ (hpb.symm ▸ hc)
  have hs : Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n) ≠ 0 :=
    (Real.sqrt_pos.mpr (dot_self_pos _ (ones_ne_zero n (by omega)))).ne'
  have hu : Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n) • u=Layer6.ones n := by
    dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
  simpa only [hu] using comassPerp_smul_vector u _ _ hs _ hr

theorem comass_allOnes_odd (n : ℕ) (hm : 2*m+1 ≤ n) :
    IsComass (allOnes n (2*m+1))
      (Real.sqrt n * ∏ r ∈ Finset.range m, Real.cot (((r : ℝ) + 1) * Real.pi / n)) := by
  have hη := ones_ne_zero n (by omega)
  have hM : weightedSign (Layer6.ones n)=signMatrix n := by
    ext i j
    simp [weightedSign,Matrix.diagonal_mul,Matrix.mul_diagonal,Layer6.ones]
  have he : compressed (Layer6.ones n)=
      perpProj ((Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n))⁻¹ • Layer6.ones n) *
        signMatrix n * perpProj ((Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n))⁻¹ • Layer6.ones n) := by
    rw [perpProj_normalized,compressed,hM]
  have hp : OnPerp ((Real.sqrt (Layer6.ones n ⬝ᵥ Layer6.ones n))⁻¹ • Layer6.ones n)
      (powerForm (compressed (Layer6.ones n)) m) := by
    rw [he]
    exact powerForm_onPerp _ (normalized_unit _ hη) _ (Layer4.signMatrix_isAlt n).1
  have hc := wedge_eta_comass _ hη _ hp _ (odd_residual_comass n hm)
  have hw := wedge_powerForm_perp (m:=m) _ hη (signMatrix n) (Layer4.signMatrix_isAlt n).1
  rw [← he] at hw
  rw [← hw] at hc
  rw [allOnes_odd_eq]
  change IsComass (wedgeOne (Layer6.ones n) (powerForm (signMatrix n) m)) _
  have hnorm : Layer6.ones n ⬝ᵥ Layer6.ones n = (n : ℝ) := by
    simp [dotProduct,Layer6.ones]
  simpa only [hnorm,Layer6.oddPairs] using hc

end CyclicPoint.Layer8b
