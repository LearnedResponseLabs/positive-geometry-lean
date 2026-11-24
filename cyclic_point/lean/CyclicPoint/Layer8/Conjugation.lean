/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Complexification
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

def cConj {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin n) (Fin r) ℂ :=
  A.map (starRingEnd ℂ)

lemma cConj_mul {n r k : ℕ} (A : Matrix (Fin n) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin k) ℂ) : cConj (A*B)=cConj A*cConj B := by
  ext i j
  simp [cConj,Matrix.mul_apply,map_sum,map_mul]

lemma cConj_adj {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℂ) : cConj Aᴴ=(cConj A)ᴴ := by
  ext i j
  simp [cConj,Matrix.conjTranspose_apply]

lemma cConj_one (n : ℕ) : cConj (1 : Matrix (Fin n) (Fin n) ℂ)=1 := by
  ext i j
  simp [cConj,Matrix.one_apply]

lemma cConj_real_diagonal {n : ℕ} (d : Fin n → ℝ) :
    cConj (Matrix.diagonal (fun i => (d i : ℂ)))=Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  simp only [cConj,Matrix.map_apply,Matrix.diagonal_apply]
  split_ifs <;> simp

lemma cConj_hermitianize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cConj (hermitianize A) = -hermitianize A := by
  ext i j
  simp [cConj,hermitianize,complexify,smul_eq_mul]

lemma cConj_frame {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ) (hU : Uᴴ*U=1) :
    (cConj U)ᴴ*cConj U=1 := by
  rw [← cConj_adj,← cConj_mul,hU,cConj_one]

lemma neg_hermitianize_topEig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (j : Fin n) :
    topEig (hermitianize_isHermitian A hA).neg j.val =
      topEig (hermitianize_isHermitian A hA) j.val := by
  let hH := hermitianize_isHermitian A hA
  obtain ⟨U,hU,hHU⟩ := sorted_spectral_frame (hermitianize A) hH
  apply topEig_of_sorted_frame _ hH.neg (cConj U) (cConj_frame U hU)
    (fun i => topEig hH i.val) (topEig_antitone hH) _ j
  have h := congrArg cConj hHU
  simpa only [cConj_mul,cConj_real_diagonal,cConj_hermitianize] using h

end CyclicPoint.Layer8
