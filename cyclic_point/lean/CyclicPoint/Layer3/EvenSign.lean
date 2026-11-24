/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Spectral
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

lemma pg_quadratic_eq_dot {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    PG.LinearAlgebra.quadratic A x = dotProduct x (A.mulVec x) := by
  simp only [PG.LinearAlgebra.quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pg_norm_eq_dot {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    PG.LinearAlgebra.normSq x = dotProduct x x := by
  simp only [PG.LinearAlgebra.normSq, dotProduct, pow_two]

lemma skew_top_compound_rayleigh {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.transpose = -M) (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : IsTopEigenspace (gram M) Q) :
    PG.LinearAlgebra.RayleighMaximum (Layer1.compound (r:=r) M)
      (Q.transpose*M*Q).det := by
  let B := Q.transpose*M*Q
  let C := Layer1.compound (r:=r) M
  have hInv : M*Q = Q*B := skew_top_invariant M hM Q hQ
  have hd : 0 ≤ B.det := skew_det_nonneg B (skew_compression M hM Q)
  have hdet : B.det ^ 2 = (Q.transpose*gram M*Q).det :=
    invariant_gram_det M Q B hQ.2.1 hInv
  constructor
  · refine ⟨pluckerOf Q, ?_, ?_⟩
    · rw [pg_norm_eq_dot, plucker_unit Q hQ.2.1]
    · rw [pg_quadratic_eq_dot, invariantPlucker M Q B hInv,
        dotProduct_smul, plucker_unit Q hQ.2.1, smul_eq_mul, mul_one]
  · intro x
    rw [pg_quadratic_eq_dot, pg_norm_eq_dot]
    have hn : 0 ≤ dotProduct x x := by
      rw [← pg_norm_eq_dot]
      exact PG.LinearAlgebra.normSq_nonneg x
    have hcs : (dotProduct x (C.mulVec x))^2 ≤
        dotProduct x x * dotProduct (C.mulVec x) (C.mulVec x) := by
      simpa only [dotProduct, pow_two] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (C.mulVec x)
    have hnorm : dotProduct (C.mulVec x) (C.mulVec x) =
        dotProduct x ((Layer1.compound (gram M)).mulVec x) := by
      calc
        dotProduct (C.mulVec x) (C.mulVec x) =
            dotProduct (C.transpose.mulVec (C.mulVec x)) x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct x ((C.transpose*C).mulVec x) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec]
        _ = _ := by rw [← compound_transpose, ← compound_mul]; rfl
    have hb := compound_gram_top_bound M Q hQ x
    rw [← hdet, ← hnorm] at hb
    have hsq : (dotProduct x (C.mulVec x))^2 ≤ (B.det * dotProduct x x)^2 := by
      have hh := mul_le_mul_of_nonneg_left hb hn
      nlinarith
    have hnn := mul_nonneg hd hn
    change dotProduct x (C.mulVec x) ≤ B.det * dotProduct x x
    nlinarith

theorem evenPositivity {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hm : 1 ≤ m) (hn : 2*m ≤ n) (Q : Matrix (Fin n) (Fin (2*m)) ℝ)
    (hQ : IsTopEigenspace (gram (weightedSign s)) Q) : OneStrictSign Q := by
  rcases lt_or_eq_of_le hn with hlt | heq
  · apply evenPositivity_of_topCompound s hs (⟨m, by omega⟩) (by omega) hlt Q hQ.2.1
      (Q.transpose * weightedSign s * Q)
    · exact skew_top_invariant _ (Layer2.weightedSkew s) Q hQ
    · exact skew_top_compound_rayleigh _ (Layer2.weightedSkew s) Q hQ
  · subst n
    exact fullFrame_sign Q hQ.2.1

end CyclicPoint.Layer3
