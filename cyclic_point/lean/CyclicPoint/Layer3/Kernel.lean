/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer3.Uniqueness
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer3

theorem projection_kills {n : ℕ} (g : Fin n → ℝ) :
    (Layer1.projection g).mulVec g = 0 := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  have hn : Layer1.normSq g ≠ 0 := by
    change dotProduct g g ≠ 0
    exact fun h => hg (dotProduct_self_eq_zero.mp h)
  funext i
  change (∑ j, ((if i = j then 1 else 0) - g i * g j / Layer1.normSq g) * g j) = 0
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hsum : (∑ j, g i * g j / Layer1.normSq g * g j) =
      g i / Layer1.normSq g * Layer1.normSq g := by
    rw [Layer1.normSq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum, div_mul_cancel₀ _ hn]
  simp

theorem compressed_kills {n : ℕ} (s : Fin n → ℝ) :
    (compressed s).mulVec s = 0 := by
  simp [compressed, ← Matrix.mulVec_mulVec, projection_kills]

lemma gram_quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic (gram M) x = dotProduct (M.mulVec x) (M.mulVec x) := by
  unfold quadratic gram
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

lemma nonzero_perpendicular {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (hQ : Orthonormal Q) (hrn : r < n) :
    ∃ x, perpendicular Q x ∧ x ≠ 0 := by
  classical
  have hc : (1 - Q*Q.transpose : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro hc
    have hp := (sub_eq_zero.mp hc).symm
    have ht := congrArg Matrix.trace hp
    rw [Matrix.trace_mul_comm, hQ] at ht
    simp only [Matrix.trace_one, Fintype.card_fin] at ht
    have he : r = n := by exact_mod_cast ht
    omega
  obtain ⟨j, hj⟩ := column_nonzero _ hc
  refine ⟨fun i => (1 - Q*Q.transpose : Matrix (Fin n) (Fin n) ℝ) i j, ?_, hj⟩
  have hz : Q.transpose * (1 - Q*Q.transpose) = 0 := by
    simp [Matrix.mul_sub, ← Matrix.mul_assoc, show Q.transpose*Q=1 from hQ]
  apply perpendicular_of_transpose_zero
  funext k
  exact congrFun (congrFun hz k) j

theorem topGram_kernel_perp {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram M) Q)
    (hrn : r < n) (g : Fin n → ℝ) (hg : M.mulVec g = 0) :
    columnsPerp g Q := by
  classical
  by_cases hr : r = 0
  · subst r
    intro j
    exact Fin.elim0 j
  letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
  obtain ⟨D, hInv⟩ := hQ.2.2.1
  obtain ⟨a, lower, upper⟩ := top_lower_value (gram M) Q hQ D hInv
  obtain ⟨x, hx, hx0⟩ := nonzero_perpendicular Q hQ.2.1 hrn
  have hnonneg : ∀ z, 0 ≤ quadratic (gram M) z := by
    intro z
    rw [gram_quadratic, dot_self_eq_pg]
    exact PG.LinearAlgebra.normSq_nonneg _
  have ha : 0 < a := by
    have hu := upper x hx hx0
    have hn := hnonneg x
    have hxnorm : 0 ≤ dotProduct x x := by
      rw [dot_self_eq_pg]
      exact PG.LinearAlgebra.normSq_nonneg _
    by_contra hh
    have hh' : a ≤ 0 := le_of_not_gt hh
    have hh'' := mul_nonpos_of_nonpos_of_nonneg hh' hxnorm
    linarith
  have hag : (gram M).mulVec g = 0 := by
    simp [gram, ← Matrix.mulVec_mulVec, hg]
  have hy : (gram M).mulVec (Q.mulVec (Q.transpose.mulVec g)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, projection_commutes _ Q hQ,
      ← Matrix.mulVec_mulVec, hag, Matrix.mulVec_zero]
  have hq : quadratic D (Q.transpose.mulVec g) = 0 := by
    rw [← frame_quadratic (gram M) Q hQ.2.1 D hInv, quadratic, hy, dotProduct_zero]
  have hl := lower (Q.transpose.mulVec g)
  rw [hq] at hl
  have hn : 0 ≤ dotProduct (Q.transpose.mulVec g) (Q.transpose.mulVec g) := by
    rw [dot_self_eq_pg]
    exact PG.LinearAlgebra.normSq_nonneg _
  have hz : Q.transpose.mulVec g = 0 := by
    apply dotProduct_self_eq_zero.mp
    nlinarith
  intro j
  have hj := congrFun hz j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

theorem oddColumnsPerp {n r : ℕ} (s : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (hQ : IsTopEigenspace (gram (compressed s)) Q)
    (hrn : r < n) : columnsPerp s Q := by
  exact topGram_kernel_perp (compressed s) Q hQ hrn s (compressed_kills s)

end CyclicPoint.Layer3
