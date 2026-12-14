/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenHull
import Laminar.StackConvex
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

/-- All ambient labels lying in a finite cell's hull. -/
def frozenExpand (X : Config n k) (C : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun a => X a ∈ convexHull ℝ (X '' (C : Set (Fin n)))

lemma frozen_subset_expand (X : Config n k) (C : Finset (Fin n)) : C ⊆ frozenExpand X C := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩

lemma frozen_expand_hull (X : Config n k) (C : Finset (Fin n)) :
    convexHull ℝ (X '' (frozenExpand X C : Set (Fin n))) = convexHull ℝ (X '' (C : Set (Fin n))) :=
  frozen_hull_eq X (frozen_subset_expand X C) (fun _ ha => (Finset.mem_filter.mp ha).2)

lemma frozen_expand_old (X : Config n k) {V C : Finset (Fin n)} (hC : C ⊆ V)
    (hv : ∀ a ∈ V, X a ∉ convexHull ℝ (X '' (V.erase a : Set (Fin n)))) {a : Fin n} (ha : a ∈ V) :
    a ∈ frozenExpand X C ↔ a ∈ C := by
  constructor
  · intro h
    by_contra hn
    exact hv a ha (labels_hull_mono X (show C ⊆ V.erase a from fun b hb =>
      Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hb), hC hb⟩) (Finset.mem_filter.mp h).2)
  · exact fun h => frozen_subset_expand X C h

lemma frozen_expand_subset_iff (X : Config n k) {V C F : Finset (Fin n)} (hC : C ⊆ V) (hF : F ⊆ V)
    (hv : ∀ a ∈ V, X a ∉ convexHull ℝ (X '' (V.erase a : Set (Fin n)))) :
    F ⊆ frozenExpand X C ↔ F ⊆ C := by
  constructor
  · exact fun h a ha => (frozen_expand_old X hC hv (hF ha)).mp (h ha)
  · exact fun h => h.trans (frozen_subset_expand X C)

lemma frozen_expand_witness (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : SplitWitness X (frozenExpand X C) inh τ g := by
  have hsub := frozen_subset_expand X C
  exact ⟨hw.1.trans hsub, hw.2.1, hw.2.2.1,
    hw.2.2.2.1.imp (fun _ h => ⟨hsub h.1, h.2⟩),
    hw.2.2.2.2.1.imp (fun _ h => ⟨hsub h.1, h.2⟩), hw.2.2.2.2.2⟩

lemma frozen_expand_child (X : Config n k) (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hs : SeparatingIn X C τ) :
    childPts X (frozenExpand X C) τ g = frozenExpand X (childPts X C τ g) := by
  ext a
  rw [childPts_mem_iff X hgp (frozen_expand_witness X hw)]
  simp only [frozenExpand, Finset.mem_filter, Finset.mem_univ, true_and,
    child_hull_eq_halfspace X (splitWitness_empty X hw) (separating_section X hgp (splitWitness_empty X hw) hs),
    Set.mem_inter_iff, Set.mem_setOf_eq]

lemma frozen_expand_certificate (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {V C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hv : ∀ a ∈ V, X a ∉ convexHull ℝ (X '' (V.erase a : Set (Fin n))))
    (hCV : C ⊆ V) (hinh : ∀ F ∈ inh, F ⊆ V) (ht : SeparatorTiling X C inh T Sp) :
    SeparatorTiling X (frozenExpand X C) inh (T.image (frozenExpand X)) Sp := by
  induction ht with
  | leaf hs =>
    rw [Finset.image_singleton]
    exact SeparatorTiling.leaf (fun τ hτ => hs τ
      ((frozen_separator_hull_iff X hk hgp (frozen_subset_expand X _) (fun _ ha => (Finset.mem_filter.mp ha).2) τ).mp hτ))
  | @split C τ inh T₁ T₂ Sp₁ Sp₂ g hs hw h₁ h₂ ih₁ ih₂ =>
    have inherit (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hwf : SplitWitness X C inh τ f) :
        ∀ F ∈ childInh X C inh τ f, F ⊆ V := by
      intro F hF
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact hw.1.trans hCV
      · exact hinh F (Finset.mem_filter.mp hF).1
    have he (f : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hwf : SplitWitness X C inh τ f) :
        childInh X (frozenExpand X C) inh τ f = childInh X C inh τ f := by
      unfold childInh
      rw [frozen_expand_child X hgp hwf hs]
      congr 1
      apply Finset.filter_congr
      intro F hF
      exact frozen_expand_subset_iff X ((childPts_subset X hwf).trans hCV) (hinh F hF) hv
    rw [Finset.image_union]
    apply SeparatorTiling.split
      ((frozen_separator_hull_iff X hk hgp (frozen_subset_expand X _) (fun _ ha => (Finset.mem_filter.mp ha).2) τ).mpr hs)
      (frozen_expand_witness X hw)
    · rw [frozen_expand_child X hgp hw hs, he g hw]
      exact ih₁ ((childPts_subset X hw).trans hCV) (inherit g hw)
    · rw [frozen_expand_child X hgp (splitWitness_neg X hw) hs, he (-g) (splitWitness_neg X hw)]
      exact ih₂ ((childPts_subset X (splitWitness_neg X hw)).trans hCV) (inherit (-g) (splitWitness_neg X hw))

lemma frozen_expand_simplex (X : Config n k) (hgp : GeneralPosition X)
    {V T : Finset (Fin n)} (hT : T.card = k + 1) (hTV : T ⊆ V)
    (hv : ∀ a ∈ V, X a ∉ convexHull ℝ (X '' (V.erase a : Set (Fin n)))) :
    frozenExpand X T = T ∪ interiorPts X V T := by
  ext a
  constructor
  · intro ha
    by_cases haV : a ∈ V
    · exact Finset.mem_union_left _ ((frozen_expand_old X hTV hv haV).mp ha)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, haV, ?_⟩
      have haT : a ∉ T := fun h => haV (hTV h)
      by_contra hn
      exact boundary_label_vertex X hgp (by omega) hn
        (by simpa only [Finset.erase_eq_of_notMem haT] using (Finset.mem_filter.mp ha).2)
  · intro ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact frozen_subset_expand X T ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, interior_subset (Finset.mem_filter.mp ha).2.2⟩

lemma frozen_stacked_certificate (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    ∃ Sp, SeparatorTiling X Finset.univ ∅ (K.image fun T => T ∪ interiorPts X V T) Sp := by
  obtain ⟨Sp, ht⟩ := frozen_stacking_certificate X hk hgp hK
  have hv := stacking_vertices X (by omega) hgp hK
  have hh := frozen_expand_certificate X (by omega) hgp hv (Finset.Subset.refl _) (by simp) ht
  have he : frozenExpand X V = Finset.univ := by
    ext a
    simp only [frozenExpand, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact frozen_stacked_hull X hK hV a (Finset.mem_univ _)
  have heT : K.image (frozenExpand X) = K.image (fun T => T ∪ interiorPts X V T) := by
    apply Finset.image_congr
    intro T hT
    exact frozen_expand_simplex X hgp (stacking_tile_card X hK T hT) (stacking_tile_subset X hK T hT) hv
  exact ⟨Sp, by simpa only [he, heT] using hh⟩

theorem stacked_interior_pieces (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) (C : Finset (Fin n)) :
    (∃ inh, Piece X C inh) ↔ ∃ T ∈ K, C = T ∪ interiorPts X V T := by
  obtain ⟨Sp, ht⟩ := frozen_stacked_certificate X hk hgp hK hV
  constructor
  · rintro ⟨inh, hp⟩
    obtain ⟨T, hT, he⟩ := Finset.mem_image.mp
      (separatorTiling_piece_mem X hk hgp SepReached.root ht hp (Finset.subset_univ _))
    exact ⟨T, hT, he.symm⟩
  · rintro ⟨T, hT, rfl⟩
    exact separatorTiling_tile_piece X SepReached.root ht _ (Finset.mem_image.mpr ⟨T, hT, rfl⟩)

end Laminar
