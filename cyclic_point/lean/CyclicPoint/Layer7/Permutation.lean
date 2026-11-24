/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer7
variable {q : ℕ}
lemma esymm_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) (j : ℕ) :
    esymm (d ∘ σ) j = esymm d j := by
  classical
  unfold esymm
  have hu : (Finset.univ : Finset (Fin q)).map σ.toEmbedding = Finset.univ := by simp
  conv_rhs => rw [← hu, Finset.powersetCard_map, Finset.sum_map]
  simp [Finset.prod_map]

theorem rankTwoPoly_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    rankTwoPoly (d ∘ σ) = rankTwoPoly d := by
  unfold rankTwoPoly
  simp_rw [esymm_perm]
end CyclicPoint.Layer7
