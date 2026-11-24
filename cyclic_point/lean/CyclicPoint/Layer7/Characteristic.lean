/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Minors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer7
variable {n q : ℕ}

lemma principal_minor_subtype (s : Fin q → ℝ) (J : Finset (Fin q)) :
    ((weightedSign s).submatrix (Subtype.val : J → Fin q) Subtype.val).det =
      if J.card % 2 = 0 then ∏ a ∈ J, s a ^ 2 else 0 := by
  classical
  rw [← Matrix.det_submatrix_equiv_self (J.orderIsoOfFin rfl).toEquiv]
  exact principal_minor s J

lemma charpoly_coefficient (s : Fin q → ℝ) (j : ℕ) (hj : j ≤ q) :
    (weightedSign s).charpoly.coeff (q-j) =
      if j % 2 = 0 then esymm (squaredWeights s) j else 0 := by
  classical
  have h := Matrix.charpoly_coeff_eq_sum_minors (weightedSign s) j (by simpa using hj)
  simp only [Fintype.card_fin, principal_minor_subtype] at h
  rw [h]
  have hc : ∀ J : Finset (Fin q), J ∈ Finset.univ.powersetCard j → J.card = j :=
    fun J hJ => (Finset.mem_powersetCard.mp hJ).2
  have hh : (∑ J ∈ Finset.univ.powersetCard j, if J.card % 2 = 0 then ∏ a ∈ J, s a ^ 2 else 0) =
      ∑ J ∈ Finset.univ.powersetCard j, if j % 2 = 0 then ∏ a ∈ J, s a ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro J hJ
    rw [hc J hJ]
  rw [hh]
  split_ifs with he
  · have hp : (-1 : ℝ)^j = 1 := (Nat.even_iff.mpr he).neg_one_pow
    simp [hp, esymm, squaredWeights]
  · simp

theorem charpoly_weightedSign (s : Fin q → ℝ) :
    (weightedSign s).charpoly = evenCharpoly (squaredWeights s) := by
  classical
  rw [(weightedSign s).charpoly.as_sum_range_C_mul_X_pow]
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Finset.sum_range_reflect]
  unfold evenCharpoly
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := by have := Finset.mem_range.mp hj; omega
  simp only [Nat.add_sub_cancel, charpoly_coefficient s j hjq]
  split_ifs <;> simp

lemma squaredWeights_blocks (D : OrderedBlocks n q) :
    squaredWeights (Layer5.blockWeights D) = sizes D := by
  funext a
  exact Real.sq_sqrt (Nat.cast_nonneg _)

theorem charpoly_sizes (D : OrderedBlocks n q) :
    (weightedSign (Layer5.blockWeights D)).charpoly = evenCharpoly (sizes D) := by
  rw [charpoly_weightedSign, squaredWeights_blocks]

end CyclicPoint.Layer7
