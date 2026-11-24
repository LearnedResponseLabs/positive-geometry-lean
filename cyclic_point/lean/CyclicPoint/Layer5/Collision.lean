/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Reduction
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k m : ℕ}

lemma weightedPart_samePlane (s : Fin q → ℝ) (Z W : Matrix (Fin k) (Fin q) ℝ)
    (hZ : FullRowRank Z) (hW : FullRowRank W) (h : SamePlane Z W) : weightedPart s Z = weightedPart s W := by
  obtain ⟨R,hR,rfl⟩ := (samePlane_iff_rowChange Z W hZ hW).mp h
  exact weightedPart_rowChange s W R hR

theorem collision_clean (D : OrderedBlocks n k) (hk : 1 ≤ k) :
    CollisionCell D (endpointMatrix D) ∧ part (endpointMatrix D) = (∏ a, blockSize D a : ℕ) ∧
    ∀ X, CollisionCell D X → part X ≤ part (endpointMatrix D) ∧
      (part X = part (endpointMatrix D) ↔ SamePlane X (endpointMatrix D)) := by
  have hid : PositiveMaximal (1 : Matrix (Fin k) (Fin k) ℝ) := by
    intro I
    have hi : TP.index I = id := (index_strictMono I).eq_id
    simp [plucker, hi]
  let Z := Matrix.diagonal (blockWeights D)
  have hZ : PositiveMaximal Z := by
    simpa only [Matrix.one_mul] using positive_scale_columns (1 : Matrix (Fin k) (Fin k) ℝ) hid _ (blockWeights_pos D)
  have he : unreduce D Z = endpointMatrix D := by
    ext a j
    dsimp [unreduce, Z, endpointMatrix]
    by_cases ha : a = D.block j
    · subst a
      simp [Matrix.diagonal_apply, (blockWeights_pos D (D.block j)).ne']
    · simp [Matrix.diagonal_apply, ha]
  have hh := collision_assemble D hk (le_refl k) Z hZ (by
    intro W hW
    have hp := samePlane_full W Z (positive_fullRank W (le_refl k) hW) (positive_fullRank Z (le_refl k) hZ)
    have hv := weightedPart_samePlane (blockWeights D) W Z
      (positive_fullRank W (le_refl k) hW) (positive_fullRank Z (le_refl k) hZ) hp
    exact ⟨hv.le, ⟨fun _ => hp, fun _ => hv⟩⟩)
  rw [he] at hh
  exact ⟨hh.1, endpoint_part D, hh.2⟩

theorem collision_even (D : OrderedBlocks n q) (hm : 1 ≤ m) (hq : 2*m < q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (weightedSign (blockWeights D))) Q) :
    ∃ X₀ : Matrix (Fin (2*m)) (Fin n) ℝ, CollisionCell D X₀ ∧
      SamePlane X₀ (unreduce D Q.transpose) ∧
      part X₀ = (Q.transpose * weightedSign (blockWeights D) * Q).det ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by
  obtain ⟨Z,hZ,R,hR,rfl⟩ := orient_positive Q (by omega)
    (evenPositivity (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ)
  have hplane := samePlane_rowChange Q.transpose R hR
  have hzrank := positive_fullRank _ hq.le hZ
  have hv := (weighted_even (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ _ hzrank).2.mpr hplane
  obtain ⟨hc,hopt⟩ := collision_assemble D (by omega) hq.le _ hZ (by
    intro W hW
    obtain ⟨hb,he⟩ := weighted_even (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ W
      (positive_fullRank W hq.le hW)
    rw [hv]
    refine ⟨hb, he.trans ?_⟩
    exact ⟨fun h => h.trans hplane.symm, fun h => h.trans hplane⟩)
  refine ⟨unreduce D (R * Q.transpose),hc,(unreduce_samePlane D _ _).mpr hplane,?_,hopt⟩
  rw [unreduce_part, hv]

theorem collision_odd (D : OrderedBlocks n q) (hm : 1 ≤ m) (hq : 2*m+1 < q)
    (Q : Matrix (Fin q) (Fin (2*m)) ℝ) (hQ : IsTopEigenspace (gram (compressed (blockWeights D))) Q) :
    ∃ X₀ : Matrix (Fin (2*m+1)) (Fin n) ℝ, CollisionCell D X₀ ∧
      SamePlane X₀ (unreduce D (lineFrame (blockWeights D) Q).transpose) ∧
      part X₀ = (n : ℝ) * (Q.transpose * compressed (blockWeights D) * Q).det ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by
  obtain ⟨Z,hZ,R,hR,rfl⟩ := orient_positive (lineFrame (blockWeights D) Q) (by omega)
    (oddPositivity (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ).2
  have hplane := samePlane_rowChange (lineFrame (blockWeights D) Q).transpose R hR
  have hzrank := positive_fullRank _ hq.le hZ
  have hv := (weighted_odd (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ _ hzrank).2.mpr hplane
  obtain ⟨hc,hopt⟩ := collision_assemble D (by omega) hq.le _ hZ (by
    intro W hW
    obtain ⟨hb,he⟩ := weighted_odd (blockWeights D) (blockWeights_pos D) hm hq.le Q hQ W
      (positive_fullRank W hq.le hW)
    rw [hv]
    refine ⟨hb, he.trans ?_⟩
    exact ⟨fun h => h.trans hplane.symm, fun h => h.trans hplane⟩)
  refine ⟨unreduce D (R * (lineFrame (blockWeights D) Q).transpose),hc,
    (unreduce_samePlane D _ _).mpr hplane,?_,hopt⟩
  rw [unreduce_part, hv, blockWeights_normSq]

theorem collision (D : OrderedBlocks n q) (hk : 2 ≤ k) (hkq : k ≤ q) :
    ∃ X₀ : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X₀ ∧
      ∀ X, CollisionCell D X → part X ≤ part X₀ ∧ (part X = part X₀ ↔ SamePlane X X₀) := by
  rcases lt_or_eq_of_le hkq with hlt | heq
  · rcases Nat.even_or_odd k with he | ho
    · obtain ⟨m,hm⟩ := he
      have he : k = 2*m := by omega
      clear hm
      subst k
      obtain ⟨Q,hQ⟩ := evenExistence (blockWeights D) (blockWeights_pos D) (by omega : 1 ≤ m) hlt.le
      obtain ⟨X,hX,_,_,hh⟩ := collision_even D (by omega) hlt Q hQ
      exact ⟨X,hX,hh⟩
    · obtain ⟨m,hm⟩ := ho
      have he : k = 2*m+1 := by omega
      clear hm
      subst k
      obtain ⟨Q,hQ⟩ := oddExistence (blockWeights D) (blockWeights_pos D) (by omega : 1 ≤ m) hlt.le
      obtain ⟨X,hX,_,_,hh⟩ := collision_odd D (by omega) hlt Q hQ
      exact ⟨X,hX,hh⟩
  · subst q
    exact ⟨endpointMatrix D, (collision_clean D (by omega)).1, (collision_clean D (by omega)).2.2⟩

theorem adjacent_collision (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n+2) :
    ∃ X₀ : Matrix (Fin k) (Fin (n+3)) ℝ, CollisionCell (adjacentBlocks n) X₀ ∧
      ∀ X, CollisionCell (adjacentBlocks n) X → part X ≤ part X₀ ∧
        (part X = part X₀ ↔ SamePlane X X₀) := collision (adjacentBlocks n) hk hkn

/-- Fixedness is a consequence of uniqueness, without an extra stabilizer premise. -/
theorem collision_fixed (D : OrderedBlocks n q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (X₀ : Matrix (Fin k) (Fin n) ℝ) (hX₀ : CollisionCell D X₀)
    (hmax : ∀ X : Matrix (Fin k) (Fin n) ℝ, CollisionCell D X → part X ≤ part X₀)
    (T : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ)
    (hT : ∀ X, CollisionCell D X → CollisionCell D (T X))
    (hTp : ∀ X, CollisionCell D X → part (T X) = part X) : SamePlane (T X₀) X₀ := by
  obtain ⟨Y,hY,hy⟩ := collision D hk hkq
  have hv : part X₀ = part Y := le_antisymm (hy X₀ hX₀).1 (hmax Y hY)
  exact ((hy (T X₀) (hT X₀ hX₀)).2.mp ((hTp X₀ hX₀).trans hv)).trans
    ((hy X₀ hX₀).2.mp hv).symm
end CyclicPoint.Layer5
