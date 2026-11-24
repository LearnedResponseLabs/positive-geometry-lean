/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Gram
import CyclicPoint.AllRank.Permutation
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q k : ℕ}

theorem collision_multiset (D D' : OrderedBlocks n q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ X₀' : Matrix (Fin k) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by
  have hd : sizes D' = sizes D ∘ σ := by ext a; simp [sizes, hσ]
  rcases lt_or_eq_of_le hkq with hlt | heq
  · rcases Nat.even_or_odd k with he | ho
    · obtain ⟨m, hm⟩ := he
      have he : k = 2*m := by omega
      clear hm
      subst k
      obtain ⟨Q, hQ⟩ := evenExistence (blockWeights D) (blockWeights_pos D) (by omega : 1 ≤ m) hlt.le
      obtain ⟨Q', hQ'⟩ := evenExistence (blockWeights D') (blockWeights_pos D') (by omega : 1 ≤ m) hlt.le
      obtain ⟨Y, hy, _, hv, hopt⟩ := collision_even D (by omega) hlt Q hQ
      obtain ⟨Y', hy', _, hv', hopt'⟩ := collision_even D' (by omega) hlt Q' hQ'
      have hc : (weightedSign (blockWeights D)).charpoly = (weightedSign (blockWeights D')).charpoly := by
        rw [charpoly_sizes, charpoly_sizes, hd]
        unfold evenCharpoly
        simp_rw [esymm_perm]
      have hh := skew_top_value_congr _ _ (Layer2.weightedSkew _) (Layer2.weightedSkew _) hc Q Q' hQ hQ'
      have hx := le_antisymm (hopt X₀ h₀).1 (hmax Y hy)
      have hx' := le_antisymm (hopt' X₀' h₀').1 (hmax' Y' hy')
      rw [hx, hx', hv, hv']
      exact hh
    · obtain ⟨m, hm⟩ := ho
      have he : k = 2*m+1 := by omega
      clear hm
      subst k
      obtain ⟨Q, hQ⟩ := oddExistence (blockWeights D) (blockWeights_pos D) (by omega : 1 ≤ m) hlt.le
      obtain ⟨Q', hQ'⟩ := oddExistence (blockWeights D') (blockWeights_pos D') (by omega : 1 ≤ m) hlt.le
      obtain ⟨Y, hy, _, hv, hopt⟩ := collision_odd D (by omega) hlt Q hQ
      obtain ⟨Y', hy', _, hv', hopt'⟩ := collision_odd D' (by omega) hlt Q' hQ'
      have hc : (compressed (blockWeights D)).charpoly = (compressed (blockWeights D')).charpoly := by
        rw [charpoly_compressed_pos _ (blockWeights_pos D) (by omega),
          charpoly_compressed_pos _ (blockWeights_pos D') (by omega),
          squaredWeights_blocks, squaredWeights_blocks, hd, oddCharpoly_perm]
      have hh := skew_top_value_congr _ _ (compressed_skew _) (compressed_skew _) hc Q Q' hQ hQ'
      have hx := le_antisymm (hopt X₀ h₀).1 (hmax Y hy)
      have hx' := le_antisymm (hopt' X₀' h₀').1 (hmax' Y' hy')
      rw [hx, hx', hv, hv', hh]
  · subst q
    obtain ⟨hc, hv, hopt⟩ := collision_clean D (by omega)
    obtain ⟨hc', hv', hopt'⟩ := collision_clean D' (by omega)
    have hx := le_antisymm (hopt X₀ h₀).1 (hmax _ hc)
    have hx' := le_antisymm (hopt' X₀' h₀').1 (hmax' _ hc')
    rw [hx, hx', hv, hv']
    congr 1
    simp_rw [hσ]
    exact (Equiv.prod_comp σ (blockSize D)).symm
end CyclicPoint.AllRank
