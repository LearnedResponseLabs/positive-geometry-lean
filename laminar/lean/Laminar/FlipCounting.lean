/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipPlanar
import Laminar.StackSeparators

set_option maxHeartbeats 1000000

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma flip_splitWitness_enlarge (X : Config n 2) {C D τ : Finset (Fin n)}
    {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X D ∅ τ g) (hDC : D ⊆ C) :
    SplitWitness X C ∅ τ g :=
  ⟨hw.1.trans hDC,hw.2.1,hw.2.2.1,
    hw.2.2.2.1.imp (fun _ h => ⟨hDC h.1,h.2⟩),
    hw.2.2.2.2.1.imp (fun _ h => ⟨hDC h.1,h.2⟩),
    fun F hF => False.elim (Finset.notMem_empty F hF)⟩

lemma flip_tiling_split_witness (X : Config n 2) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) :
    ∀ τ ∈ Sp, ∃ g, SplitWitness X C ∅ τ g := by
  induction ht with
  | leaf => simp
  | split hw h₁ h₂ ih₁ ih₂ =>
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact ⟨_,splitWitness_empty X hw⟩
    rcases Finset.mem_union.mp hσ with hσ | hσ
    · obtain ⟨g,hg⟩ := ih₁ σ hσ
      exact ⟨g,flip_splitWitness_enlarge X hg (childPts_subset X hw)⟩
    · obtain ⟨g,hg⟩ := ih₂ σ hσ
      exact ⟨g,flip_splitWitness_enlarge X hg (childPts_subset X (splitWitness_neg X hw))⟩

lemma flip_tiling_split_separating (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))} (ht : Tiling X C inh T Sp) :
    ∀ τ ∈ Sp, SeparatingIn X C τ := by
  intro τ hτ
  obtain ⟨g,hg⟩ := flip_tiling_split_witness X ht τ hτ
  exact flip_planar_split_separating X hgp hcp hg

lemma flip_children_card (X : Config n 2) (hgp : GeneralPosition X)
    {C τ : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ} (hw : SplitWitness X C inh τ g) :
    (childPts X C τ g).card + (childPts X C τ (-g)).card = C.card + 2 := by
  classical
  have hu : childPts X C τ g ∪ childPts X C τ (-g) = C := by
    ext a
    simp only [Finset.mem_union,childPts_mem_iff X hgp hw,
      childPts_mem_iff X hgp (splitWitness_neg X hw),AffineMap.coe_neg,Pi.neg_apply,neg_nonneg]
    constructor
    · tauto
    · intro ha
      rcases le_total 0 (g (X a)) with h | h
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨ha,h⟩
  have hi : childPts X C τ g ∩ childPts X C τ (-g) = τ := by
    apply Finset.Subset.antisymm
    · exact subset_both_children X Finset.inter_subset_left Finset.inter_subset_right
    · exact Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
  have hh := Finset.card_union_add_card_inter (childPts X C τ g) (childPts X C τ (-g))
  rw [hu,hi,hw.2.1] at hh
  exact hh.symm

lemma flip_planar_splits_card (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hr : Reached X C inh) (hC : 3 ≤ C.card) :
    Sp.card = C.card - 3 := by
  classical
  induction ht with
  | leaf hterm =>
    have := flip_planar_terminal_card X hgp hcp hr hterm
    simp only [Finset.card_empty]
    omega
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hSp : Disjoint Sp₁ Sp₂ := by
      apply Finset.disjoint_left.mpr
      intro σ hσ₁ hσ₂
      have hs₁ := flip_tiling_split_separating X hgp hcp h₁ σ hσ₁
      have hs₂ := flip_tiling_split_separating X hgp hcp h₂ σ hσ₂
      have he : σ = τ := Finset.eq_of_subset_of_card_le (subset_both_children X hs₁.1 hs₂.1)
        (by rw [hs₁.2.1,hw.2.1])
      subst σ
      exact supporting_not_separating X hgp (child_cut_supporting X hw) hs₁
    have hn : τ ∉ Sp₁ ∪ Sp₂ := by
      intro hτ
      rcases Finset.mem_union.mp hτ with hτ | hτ
      · exact supporting_not_separating X hgp (child_cut_supporting X hw)
          (flip_tiling_split_separating X hgp hcp h₁ τ hτ)
      · exact supporting_not_separating X hgp (child_cut_supporting X (splitWitness_neg X hw))
          (flip_tiling_split_separating X hgp hcp h₂ τ hτ)
    rw [Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint hSp,
      ih₁ (Reached.split hr hw) (child_card_lower X hw),
      ih₂ (Reached.split hr (splitWitness_neg X hw)) (child_card_lower X (splitWitness_neg X hw))]
    have := flip_children_card X hgp hw
    have := child_card_lower X hw
    have := child_card_lower X (splitWitness_neg X hw)
    omega

lemma flip_inherited_unique (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C F a b : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) (hF : F ∈ inh)
    (ha : a ∈ T) (hb : b ∈ T) (hFa : F ⊆ a) (hFb : F ⊆ b) : a = b := by
  induction ht with
  | leaf => exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hs := flip_planar_split_separating X hgp hcp (splitWitness_empty X hw)
    have hcross : ∀ {a b}, a ∈ T₁ → b ∈ T₂ → F ⊆ a → F ⊆ b → False := by
      intro a b ha hb hFa hFb
      have hsub := subset_both_children X
        (hFa.trans (tiling_tile_subset X h₁ a ha)) (hFb.trans (tiling_tile_subset X h₂ b hb))
      have hFs := reached_inherited_supporting X hr F hF
      have he : F = τ := Finset.eq_of_subset_of_card_le hsub (by rw [hw.2.1,hFs.2.1])
      exact supporting_not_separating X hgp (he ▸ hFs) hs
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact ih₁ (Reached.split hr hw)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hF,hFa.trans (tiling_tile_subset X h₁ a ha)⟩)) ha hb
    · exact False.elim (hcross ha hb hFa hFb)
    · exact False.elim (hcross hb ha hFb hFa)
    · exact ih₂ (Reached.split hr (splitWitness_neg X hw))
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hF,hFa.trans (tiling_tile_subset X h₂ a ha)⟩)) ha hb

lemma flip_carriers_unique (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C F a b u : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) (hF : F.card = 2)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hFa : F ⊆ a) (hFb : F ⊆ b)
    (hu : u ∈ T) (hFu : F ⊆ u) : u = a ∨ u = b := by
  induction ht with
  | leaf =>
    exact False.elim (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hcross {v w} (hv : v ∈ T₁) (hw' : w ∈ T₂) (hFv : F ⊆ v) (hFw : F ⊆ w) : F = τ :=
      Finset.eq_of_subset_of_card_le
        (subset_both_children X (hFv.trans (tiling_tile_subset X h₁ v hv))
          (hFw.trans (tiling_tile_subset X h₂ w hw'))) (by rw [hF,hw.2.1])
    have hu₁ {v w} (hv : v ∈ T₁) (hw' : w ∈ T₁) (hτv : τ ⊆ v) (hτw : τ ⊆ w) : v = w :=
      flip_inherited_unique X hgp hcp (Reached.split hr hw) h₁
        (Finset.mem_insert_self _ _) hv hw' hτv hτw
    have hu₂ {v w} (hv : v ∈ T₂) (hw' : w ∈ T₂) (hτv : τ ⊆ v) (hτw : τ ⊆ w) : v = w :=
      flip_inherited_unique X hgp hcp (Reached.split hr (splitWitness_neg X hw)) h₂
        (Finset.mem_insert_self _ _) hv hw' hτv hτw
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb <;>
      rcases Finset.mem_union.mp hu with hu | hu
    · exact ih₁ (Reached.split hr hw) ha hb hu
    · have he := hcross ha hu hFa hFu
      exact False.elim (hab (hu₁ ha hb (he ▸ hFa) (he ▸ hFb)))
    · have he := hcross ha hb hFa hFb
      exact Or.inl (hu₁ hu ha (he ▸ hFu) (he ▸ hFa))
    · have he := hcross ha hb hFa hFb
      exact Or.inr (hu₂ hu hb (he ▸ hFu) (he ▸ hFb))
    · have he := hcross hb ha hFb hFa
      exact Or.inr (hu₁ hu hb (he ▸ hFu) (he ▸ hFb))
    · have he := hcross hb ha hFb hFa
      exact Or.inl (hu₂ hu ha (he ▸ hFu) (he ▸ hFa))
    · have he := hcross hu ha hFu hFa
      exact False.elim (hab (hu₂ ha hb (he ▸ hFa) (he ▸ hFb)))
    · exact ih₂ (Reached.split hr (splitWitness_neg X hw)) ha hb hu

lemma flip_planar_tiles_count (X : Config n 2) (hgp : GeneralPosition X) (hcp : ConvexPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hr : Reached X C inh) (hC : 3 ≤ C.card) :
    T.card = C.card - 2 := by
  classical
  induction ht with
  | leaf hterm =>
    have := flip_planar_terminal_card X hgp hcp hr hterm
    simp only [Finset.card_singleton]
    omega
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hd : Disjoint T₁ T₂ := by
      apply Finset.disjoint_left.mpr
      intro t ht₁ ht₂
      have hs := subset_both_children X (tiling_tile_subset X h₁ t ht₁)
        (tiling_tile_subset X h₂ t ht₂)
      have hc := Finset.card_le_card hs
      rw [flip_planar_tile_card X hgp hcp h₁ (Reached.split hr hw)
        (child_card_lower X hw) t ht₁,hw.2.1] at hc
      omega
    rw [Finset.card_union_of_disjoint hd,
      ih₁ (Reached.split hr hw) (child_card_lower X hw),
      ih₂ (Reached.split hr (splitWitness_neg X hw)) (child_card_lower X (splitWitness_neg X hw))]
    have := flip_children_card X hgp hw
    have := child_card_lower X hw
    have := child_card_lower X (splitWitness_neg X hw)
    omega

end Laminar
