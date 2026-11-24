/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7.Top
import CyclicPoint.Layer7.Permutation
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer7
variable {n q : ℕ}

theorem rank_two_value (D : OrderedBlocks n q) (hq : 2 ≤ q) :
    ∃ X₀ : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      0 < part X₀ ∧ (rankTwoPoly (sizes D)).eval (part X₀) = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (sizes D)).eval t = 0 → t ≤ part X₀ := by
  rcases eq_or_lt_of_le hq with he | he
  · subst q
    obtain ⟨hc, hv, hmax⟩ := collision_clean D (by decide)
    have hQ := fullFrame_top (gram (weightedSign (blockWeights D))) (by
      simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
    have ht := rankTwo_top (blockWeights D) (blockWeights_pos D) 1 hQ
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, squaredWeights_blocks] at ht
    have hd : (weightedSign (blockWeights D)).det = part (endpointMatrix D) := by
      rw [hv, weightedSign, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, signMatrix_det]
      norm_num
      rw [← pow_two, mul_pow]
      simp only [blockWeights, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hd] at ht
    exact ⟨endpointMatrix D, hc, hmax, ht⟩
  · obtain ⟨Q, hQ⟩ := evenExistence (blockWeights D) (blockWeights_pos D) (m := 1) (by decide) hq
    obtain ⟨X, hc, _, hv, hmax⟩ := collision_even D (m := 1) (by decide) he Q hQ
    have ht := rankTwo_top (blockWeights D) (blockWeights_pos D) Q hQ
    rw [squaredWeights_blocks, ← hv] at ht
    exact ⟨X, hc, hmax, ht⟩

theorem rank_two_multiset (D D' : OrderedBlocks n q) (hq : 2 ≤ q) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ a, blockSize D' a = blockSize D (σ a)) (X₀ X₀' : Matrix (Fin 2) (Fin n) ℝ)
    (h₀ : CollisionCell D X₀) (h₀' : CollisionCell D' X₀')
    (hmax : ∀ X : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (hmax' : ∀ X : Matrix (Fin 2) (Fin n) ℝ, CollisionCell D' X → part X ≤ part X₀') : part X₀ = part X₀' := by
  obtain ⟨Y, hy, hymax, _, hyroot, hyupper⟩ := rank_two_value D hq
  obtain ⟨Y', hy', hymax', _, hyroot', hyupper'⟩ := rank_two_value D' hq
  have he : rankTwoPoly (sizes D') = rankTwoPoly (sizes D) := by
    have hd : sizes D' = sizes D ∘ σ := by ext a; simp [sizes, hσ]
    rw [hd, rankTwoPoly_perm]
  have hval : part X₀ = part Y := le_antisymm (hymax X₀ h₀).1 (hmax Y hy)
  have hval' : part X₀' = part Y' := le_antisymm (hymax' X₀' h₀').1 (hmax' Y' hy')
  rw [hval, hval']
  rw [he] at hyroot' hyupper'
  exact le_antisymm (hyupper' _ hyroot) (hyupper _ hyroot')

theorem rankTwoPoly_ones (hn : 2 ≤ n) :
    (rankTwoPoly (fun _ : Fin n => (1 : ℝ))).eval (Layer6.cyclicValue 2 n) = 0 ∧
      ∀ t : ℝ, (rankTwoPoly (fun _ : Fin n => (1 : ℝ))).eval t = 0 → t ≤ Layer6.cyclicValue 2 n := by
  have h := rankTwo_top (Layer6.ones n) (by intro a; exact zero_lt_one)
    (firstColumns (Layer6.evenFourier n) hn) (Layer6.evenFourier_top (m := 1) (by decide) hn)
  rw [Layer6.even_value (m := 1) (by decide) hn] at h
  have he : squaredWeights (Layer6.ones n) = (fun _ : Fin n => (1 : ℝ)) := by
    funext a
    change (1 : ℝ)^2 = 1
    norm_num
  rw [he] at h
  exact h.2
end CyclicPoint.Layer7
