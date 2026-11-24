/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Evaluation
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

/-- Extract a maximal oriented singular pair by the real Gram Rayleigh principle. -/
lemma maximal_skew_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hA0 : A ≠ 0) :
    ∃ (σ : ℝ) (x y : Fin n → ℝ), 0 < σ ∧ dotProduct x x = 1 ∧
      dotProduct y y = 1 ∧ dotProduct x y = 0 ∧
      A.mulVec x = (-σ) • y ∧ A.mulVec y = σ • x ∧
      ∀ z, dotProduct (A.mulVec z) (A.mulVec z) ≤ σ^2 * dotProduct z z := by
  classical
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    exact hA0 (Subsingleton.elim _ _)
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hG : (gram A).IsSymm := by
    change (A.transpose * A).transpose = A.transpose * A
    simp [Matrix.transpose_mul]
  obtain ⟨L,hL⟩ := PG.LinearAlgebra.rayleighMaximum (gram A) hG
  have hbound (z : Fin n → ℝ) :
      dotProduct (A.mulVec z) (A.mulVec z) ≤ L * dotProduct z z := by
    have h := hL.2 z
    rw [pg_quadratic_eq_dot, pg_norm_eq_dot] at h
    change quadratic (gram A) z ≤ L * dotProduct z z at h
    rwa [gram_quadratic] at h
  have hLpos : 0 < L := by
    obtain ⟨j,hj⟩ := column_nonzero A hA0
    have hv : A.mulVec (Pi.single j 1) ≠ 0 := by
      intro hz
      apply hj
      funext i
      have h := congrFun hz i
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using h
    have hp : 0 < dotProduct (A.mulVec (Pi.single j 1)) (A.mulVec (Pi.single j 1)) := by
      rw [dot_self_eq_pg]
      exact PG.LinearAlgebra.normSq_pos _ hv
    have hb := hbound (Pi.single j 1)
    simpa only [single_one_dotProduct, Pi.single_eq_same, mul_one] using hp.trans_le hb
  obtain ⟨x,hx,hxL⟩ := hL.1
  have hx1 : dotProduct x x = 1 := by simpa only [pg_norm_eq_dot] using hx
  have heig : (gram A).mulVec x = L • x := by
    have h := (PG.LinearAlgebra.rayleighEquality (gram A) hG L hL x).mp (by rw [hx,hxL,mul_one])
    funext i
    exact h i
  have hAx : dotProduct (A.mulVec x) (A.mulVec x) = L := by
    rw [← gram_quadratic]
    simpa only [pg_quadratic_eq_dot, quadratic] using hxL
  let σ := Real.sqrt L
  have hσ : 0 < σ := Real.sqrt_pos.mpr hLpos
  have hσ2 : σ^2 = L := Real.sq_sqrt hLpos.le
  let y := (-σ⁻¹) • A.mulVec x
  refine ⟨σ,x,y,hσ,hx1,?_,?_,?_,?_,?_⟩
  · change dotProduct ((-σ⁻¹) • A.mulVec x) ((-σ⁻¹) • A.mulVec x) = 1
    rw [smul_dotProduct, dotProduct_smul, hAx, smul_eq_mul, smul_eq_mul, ← hσ2]
    field_simp
  · dsimp [y]
    rw [dotProduct_smul, skew_quadratic_zero A hA]
    simp
  · dsimp [y]
    rw [smul_smul]
    simp [ne_of_gt hσ]
  · have hAA : A.mulVec (A.mulVec x) = -L • x := by
      have h := heig
      simp only [gram, hA, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at h
      have hh := congrArg Neg.neg h
      simpa using hh
    dsimp [y]
    rw [Matrix.mulVec_smul, hAA, smul_smul]
    congr 1
    rw [← hσ2]
    field_simp
  · intro z
    rw [hσ2]
    exact hbound z

end CyclicPoint.Layer8
