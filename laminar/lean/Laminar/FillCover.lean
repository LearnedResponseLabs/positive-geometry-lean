/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillTilings

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma splitWitness_empty (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : SplitWitness X C ∅ τ g :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩

lemma tiling_hulls_subset (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) :
    (⋃ t ∈ T, convexHull ℝ (X '' (t : Set (Fin n)))) ⊆ convexHull ℝ (X '' (C : Set (Fin n))) := by
  exact Set.iUnion₂_subset fun t ht' => labels_hull_mono X (tiling_tile_subset X ht t ht')

lemma tiles_closed (X : Config n k) (T : Finset (Finset (Fin n))) :
    IsClosed (⋃ t ∈ T, convexHull ℝ (X '' (t : Set (Fin n)))) := by
  exact isClosed_biUnion_finset fun t _ => ((t.finite_toSet.image X).isCompact_convexHull ℝ).isClosed

lemma fills_split_cover (X : Config n k) {C τ : Finset (Fin n)}
    {inh T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g)
    (h₁ : Tiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁)
    (h₂ : Tiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂)
    (hf : Fills X C (T₁ ∪ T₂)) :
    convexHull ℝ (X '' (childPts X C τ g : Set (Fin n))) ∪
      convexHull ℝ (X '' (childPts X C τ (-g) : Set (Fin n))) =
        convexHull ℝ (X '' (C : Set (Fin n))) := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (labels_hull_mono X (childPts_subset X hw))
      (labels_hull_mono X (childPts_subset X (splitWitness_neg X hw)))
  · intro y hy
    rw [← hf] at hy
    obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.mp hy
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Or.inl (labels_hull_mono X (tiling_tile_subset X h₁ t ht) hy)
    · exact Or.inr (labels_hull_mono X (tiling_tile_subset X h₂ t ht) hy)

lemma fills_child (X : Config n k) {C τ : Finset (Fin n)}
    {inh T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g)
    (h₁ : Tiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁)
    (h₂ : Tiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂)
    (hf : Fills X C (T₁ ∪ T₂)) : Fills X (childPts X C τ g) T₁ := by
  apply Set.Subset.antisymm (tiling_hulls_subset X h₁)
  intro y hy
  obtain ⟨p, hp, hpg⟩ := hw.2.2.2.1
  have hpC : X p ∈ convexHull ℝ (X '' (C : Set (Fin n))) := subset_convexHull ℝ _ ⟨p, hp, rfl⟩
  have hyC := labels_hull_mono X (childPts_subset X hw) hy
  have hyg := child_hull_nonneg X hw y hy
  have hs : openSegment ℝ (X p) y ⊆ ⋃ t ∈ T₁, convexHull ℝ (X '' (t : Set (Fin n))) := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hzC := (convex_convexHull ℝ _) hpC hyC ha.le hb.le hab
    have hzg : 0 < g (a • X p + b • y) := by
      rw [affine_combo g _ _ a b hab]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hpg) (mul_nonneg hb.le hyg)
    rw [← hf] at hzC
    obtain ⟨t, ht, hz⟩ := Set.mem_iUnion₂.mp hzC
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Set.mem_iUnion₂.mpr ⟨t, ht, hz⟩
    · have hn := child_hull_nonneg X (splitWitness_neg X hw) _
        (labels_hull_mono X (tiling_tile_subset X h₂ t ht) hz)
      change 0 ≤ -g (a • X p + b • y) at hn
      linarith
  exact closure_minimal hs (tiles_closed X T₁)
    (segment_subset_closure_openSegment (right_mem_segment ℝ (X p) y))

lemma fills_children (X : Config n k) {C τ : Finset (Fin n)}
    {inh T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g)
    (h₁ : Tiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁)
    (h₂ : Tiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂)
    (hf : Fills X C (T₁ ∪ T₂)) :
    Fills X (childPts X C τ g) T₁ ∧ Fills X (childPts X C τ (-g)) T₂ := by
  refine ⟨fills_child X hw h₁ h₂ hf, ?_⟩
  apply fills_child X (splitWitness_neg X hw) h₂
    (by simpa only [neg_neg] using h₁)
  simpa only [Finset.union_comm] using hf

lemma fills_leaf (X : Config n k) (C : Finset (Fin n)) : Fills X C {C} := by
  simp [Fills]

lemma fills_union (X : Config n k) {C A B : Finset (Fin n)}
    {T₁ T₂ : Finset (Finset (Fin n))} (h₁ : Fills X A T₁) (h₂ : Fills X B T₂)
    (hc : convexHull ℝ (X '' (A : Set (Fin n))) ∪ convexHull ℝ (X '' (B : Set (Fin n))) =
      convexHull ℝ (X '' (C : Set (Fin n)))) : Fills X C (T₁ ∪ T₂) := by
  rw [Fills, Finset.set_biUnion_union, h₁, h₂, hc]

end Laminar
