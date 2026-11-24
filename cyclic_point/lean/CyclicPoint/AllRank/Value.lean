/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Roots
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {n q m : ℕ}

/-- The accepted assembly proof also covers the full odd endpoint. -/
lemma collision_odd_le (D : OrderedBlocks n q) (hm : 1 ≤ m) (hq : 2*m+1 ≤ q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed (blockWeights D))) Q) :
    ∃ X₀ : Matrix (Fin (2*m+1)) (Fin n) ℝ, CollisionCell D X₀ ∧
      SamePlane X₀ (unreduce D (lineFrame (blockWeights D) Q).transpose) ∧
      part X₀ = (n : ℝ) * (Q.transpose * compressed (blockWeights D) * Q).det ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by
  obtain ⟨Z,hZ,R,hR,rfl⟩ := orient_positive (lineFrame (blockWeights D) Q) (by omega)
    (oddPositivity (blockWeights D) (blockWeights_pos D) hm hq Q hQ).2
  have hplane := samePlane_rowChange (lineFrame (blockWeights D) Q).transpose R hR
  have hzrank := positive_fullRank _ hq hZ
  have hv := (weighted_odd (blockWeights D) (blockWeights_pos D) hm hq Q hQ _ hzrank).2.mpr hplane
  obtain ⟨hc,hopt⟩ := collision_assemble D (by omega) hq _ hZ (by
    intro W hW
    obtain ⟨hb,he⟩ := weighted_odd (blockWeights D) (blockWeights_pos D) hm hq Q hQ W
      (positive_fullRank W hq hW)
    rw [hv]
    refine ⟨hb, he.trans ?_⟩
    exact ⟨fun h => h.trans hplane.symm, fun h => h.trans hplane⟩)
  refine ⟨unreduce D (R * (lineFrame (blockWeights D) Q).transpose),hc,
    (unreduce_samePlane D _ _).mpr hplane,?_,hopt⟩
  rw [unreduce_part, hv, blockWeights_normSq]

theorem rank_three_value (D : OrderedBlocks n q) (hq : 3 ≤ q) :
    ∃ X₀ : Matrix (Fin 3) (Fin n) ℝ, CollisionCell D X₀ ∧
      (∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀)) ∧
      0 < part X₀ ∧ (oddRootPoly (sizes D)).eval (part X₀ / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (sizes D)).eval t = 0 → t ≤ part X₀ / n := by
  obtain ⟨Q, hQ⟩ := oddExistence (blockWeights D) (blockWeights_pos D) (m := 1) (by decide) hq
  obtain ⟨X, hc, _, hv, hmax⟩ := collision_odd_le D (m := 1) (by decide) hq Q hQ
  have ht := oddRoot_top (blockWeights D) (blockWeights_pos D) hq Q hQ
  rw [squaredWeights_blocks] at ht
  have hqn : q ≤ n := by simpa using Fintype.card_le_of_surjective D.block D.onto
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv : part X / n = (Q.transpose * compressed (blockWeights D) * Q).det := by
    rw [hv]; field_simp
  refine ⟨X, hc, hmax, ?_, ?_⟩
  · rw [hv]; exact mul_pos hn ht.1
  · rw [hdiv]; exact ht.2

theorem oddRootPoly_ones (hn : 3 ≤ n) :
    (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval (Layer6.cyclicValue 3 n / n) = 0 ∧
      ∀ t : ℝ, (oddRootPoly (fun _ : Fin n => (1 : ℝ))).eval t = 0 → t ≤ Layer6.cyclicValue 3 n / n := by
  have hdim : 2*1 ≤ n-1 := by omega
  have h := oddRoot_top (Layer6.ones n) (by intro a; exact zero_lt_one) hn
    (firstColumns (Layer6.oddFourier n) hdim) (Layer6.oddFourier_top (m := 1) (by decide) hdim)
  have hv := Layer6.odd_value (m := 1) (by decide) hdim
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hd : ((firstColumns (Layer6.oddFourier n) hdim).transpose * compressed (Layer6.ones n) *
      firstColumns (Layer6.oddFourier n) hdim).det = Layer6.cyclicValue 3 n / n := by
    rw [← hv]; field_simp
  rw [hd] at h
  have he : squaredWeights (Layer6.ones n) = (fun _ : Fin n => (1 : ℝ)) := by
    funext a
    change (1 : ℝ)^2 = 1
    norm_num
  rw [he] at h
  exact h.2
end CyclicPoint.AllRank
