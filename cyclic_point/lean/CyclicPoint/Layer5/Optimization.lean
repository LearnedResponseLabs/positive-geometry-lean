/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Charts
import CyclicPoint.Layer5.Border
import CyclicPoint.Layer3
import CyclicPoint.Layer4
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {q k : ℕ}

lemma weightedPart_rowChange (s : Fin q → ℝ) (Z : Matrix (Fin k) (Fin q) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : R.det ≠ 0) : weightedPart s (R * Z) = weightedPart s Z := by
  have he : (R * Z) * (R * Z).transpose = R * (Z * Z.transpose) * R.transpose := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  unfold weightedPart
  simp_rw [rowChangeMinor, ← mul_assoc, mul_comm (coefficient s _) R.det, mul_assoc]
  rw [← Finset.mul_sum, he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [mul_pow]
  field_simp
  <;> ring

lemma orthonormal_fullRank (Q : Matrix (Fin q) (Fin k) ℝ) (hQ : Orthonormal Q) :
    FullRowRank Q.transpose := by
  intro u v huv
  have hh := congrArg (fun x => x ᵥ* Q) huv
  change (u ᵥ* Q.transpose) ᵥ* Q = (v ᵥ* Q.transpose) ᵥ* Q at hh
  have hqq : Q.transpose * Q = 1 := hQ
  simpa only [Matrix.vecMul_vecMul, hqq, Matrix.vecMul_one] using hh

lemma plucker_transpose (Q : Matrix (Fin q) (Fin k) ℝ) : plucker Q.transpose = pluckerOf Q := by
  ext I
  exact Matrix.det_transpose _

lemma samePlane_full (Z W : Matrix (Fin k) (Fin k) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W) :
    SamePlane Z W := by
  have hw : W.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det W).mp (Matrix.vecMul_injective_iff_isUnit.mp hW))
  have hz : Z.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det Z).mp (Matrix.vecMul_injective_iff_isUnit.mp hZ))
  apply (samePlane_iff_rowChange Z W hZ hW).mpr
  refine ⟨Z * W⁻¹, ?_, ?_⟩
  · simp [Matrix.det_mul, hz, hw]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hw), Matrix.mul_one]

lemma perron_line {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (L : ℝ) (v p : ι → ℝ)
    (hp : p ≠ 0) (he : PG.LinearAlgebra.Eigen H L p)
    (hl : ∀ x, PG.LinearAlgebra.Eigen H L x ↔ ∃ c : ℝ, x = c • v) :
    ∀ x, PG.LinearAlgebra.Eigen H L x → ∃ c : ℝ, x = c • p := by
  obtain ⟨b,hb⟩ := (hl p).mp he
  have hb0 : b ≠ 0 := by intro hz; simp [hz] at hb; exact hp hb
  intro x hx
  obtain ⟨a,ha⟩ := (hl x).mp hx
  refine ⟨a/b, ?_⟩
  rw [ha, hb, smul_smul, div_mul_cancel₀ _ hb0]

lemma weighted_operator (s : Fin q → ℝ) (H : Matrix (Bases q k) (Bases q k) ℝ)
    (L : ℝ) (Q : Matrix (Fin q) (Fin k) ℝ) (hQ : Orthonormal Q)
    (hRay : PG.LinearAlgebra.RayleighMaximum H L)
    (hEig : PG.LinearAlgebra.Eigen H L (pluckerOf Q))
    (hNum : ∀ Z : Matrix (Fin k) (Fin q) ℝ,
      (∑ I, coefficient s I * plucker Z I)^2 = PG.LinearAlgebra.quadratic H (plucker Z))
    (hEq : ∀ Z : Matrix (Fin k) (Fin q) ℝ, FullRowRank Z →
      PG.LinearAlgebra.quadratic H (plucker Z) = L * PG.LinearAlgebra.normSq (plucker Z) →
      SamePlane Z Q.transpose)
    (Z : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) :
    weightedPart s Z ≤ L ∧ (weightedPart s Z = L ↔ SamePlane Z Q.transpose) := by
  have hp := gram_pos Z hZ
  have norm (A : Matrix (Fin k) (Fin q) ℝ) :
      (A * A.transpose).det = PG.LinearAlgebra.normSq (plucker A) := gram_plucker A
  have value : weightedPart s Q.transpose = L := by
    unfold weightedPart
    rw [hNum, plucker_transpose, norm, plucker_transpose]
    rw [PG.LinearAlgebra.quadratic_eigen H L _ hEig]
    have hu : PG.LinearAlgebra.normSq (pluckerOf Q) = 1 := by
      rw [pg_norm_eq_dot, plucker_unit Q hQ]
    rw [hu, mul_one, div_one]
  constructor
  · unfold weightedPart
    rw [div_le_iff₀ hp, hNum, norm]
    exact hRay.2 _
  · constructor
    · intro hv
      apply hEq Z hZ
      have hpn : PG.LinearAlgebra.normSq (plucker Z) ≠ 0 := by rw [← norm]; exact hp.ne'
      exact (div_eq_iff hpn).mp (by simpa only [weightedPart, hNum, norm] using hv)
    · intro hs
      obtain ⟨R,hR,rfl⟩ := (samePlane_iff_rowChange Z Q.transpose hZ (orthonormal_fullRank Q hQ)).mp hs
      rw [weightedPart_rowChange s _ R hR, value]

lemma samePlane_of_eigenline (H : Matrix (Bases q k) (Bases q k) ℝ) (L : ℝ)
    (Q : Matrix (Fin q) (Fin k) ℝ) (hQ : Orthonormal Q)
    (hl : ∀ x, PG.LinearAlgebra.Eigen H L x → ∃ c : ℝ, x = c • pluckerOf Q)
    (Z : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z)
    (he : PG.LinearAlgebra.Eigen H L (plucker Z)) : SamePlane Z Q.transpose := by
  obtain ⟨c,hc⟩ := hl _ he
  have hc0 : c ≠ 0 := by
    intro hz
    obtain ⟨I,hI⟩ := exists_plucker_ne_zero Z hZ
    have hh := congrFun hc I
    simp only [hz, zero_smul, Pi.zero_apply] at hh
    exact hI hh
  apply samePlane_of_plucker Z Q.transpose hZ (orthonormal_fullRank Q hQ) c hc0
  intro I
  rw [plucker_transpose]
  exact congrFun hc I

set_option backward.isDefEq.respectTransparency false in
theorem weighted_even {m : ℕ} (s : Fin q → ℝ) (hs : ∀ a, 0 < s a) (hm : 1 ≤ m) (hq : 2*m ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (weightedSign s)) Q)
    (Z : Matrix (Fin (2*m)) (Fin q) ℝ) (hZ : FullRowRank Z) :
    weightedPart s Z ≤ (Q.transpose * weightedSign s * Q).det ∧
    (weightedPart s Z = (Q.transpose * weightedSign s * Q).det ↔ SamePlane Z Q.transpose) := by
  let H := Layer1.compound (r:=2*m) (weightedSign s)
  let L := (Q.transpose * weightedSign s * Q).det
  have hr : Even (2*m) := ⟨m, by omega⟩
  have hRay := skew_top_compound_rayleigh (weightedSign s) (Layer2.weightedSkew s) Q hQ
  have hEig : PG.LinearAlgebra.Eigen H L (pluckerOf Q) := by
    intro I
    exact congrFun (invariantPlucker (weightedSign s) Q _
      (skew_top_invariant _ (Layer2.weightedSkew s) Q hQ)) I
  apply weighted_operator s H L Q hQ.2.1 hRay hEig ?_ ?_ Z hZ
  · intro W
    rw [Layer4.even_numerator_quadratic]
    unfold PG.LinearAlgebra.quadratic
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    exact congrArg (fun x => x * plucker W J) (mul_comm _ _)
  · intro W hW hv
    rcases lt_or_eq_of_le hq with hlt | heq
    · letI := Layer2.bases_nonempty hq
      obtain ⟨L',v,hR,_,_,_,hl⟩ := Layer2.evenCompoundPerron hr (by omega) hlt s hs
      have heL : L' = L := rayleighValue_unique _ _ _ hR hRay
      subst L'
      have he : PG.LinearAlgebra.Eigen H L (plucker W) := by
        apply (PG.LinearAlgebra.rayleighEquality H ?_ L hRay _).mp hv
        apply Matrix.IsSymm.ext
        intro I J
        exact Layer1.evenSymmetric _ (Layer2.weightedSkew s) hr J I
      exact samePlane_of_eigenline H L Q hQ.2.1
        (perron_line H L v _ (plucker_ne_zero Q hQ.2.1) hEig hl) W hW he
    · subst q
      exact samePlane_full W Q.transpose hW (orthonormal_fullRank Q hQ.2.1)

end CyclicPoint.Layer5
