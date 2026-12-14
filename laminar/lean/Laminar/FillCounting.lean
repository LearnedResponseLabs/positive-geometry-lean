/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillCriterion

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma subset_both_children (X : Config n k) {C τ D : Finset (Fin n)}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (h₁ : D ⊆ childPts X C τ g)
    (h₂ : D ⊆ childPts X C τ (-g)) : D ⊆ τ := by
  intro a ha
  by_contra hn
  have hp := (Finset.mem_filter.mp ((Finset.mem_union.mp (h₁ ha)).resolve_right hn)).2
  have hm := (Finset.mem_filter.mp ((Finset.mem_union.mp (h₂ ha)).resolve_right hn)).2
  change 0 < -g (X a) at hm
  linarith

lemma separatorTiling_tile_subset (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : SeparatorTiling X C inh T Sp) :
    ∀ t ∈ T, t ⊆ C := by
  induction ht with
  | leaf hs => simp
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (ih₁ t ht).trans (childPts_subset X hw)
    · exact (ih₂ t ht).trans (childPts_subset X (splitWitness_neg X hw))

lemma separatorTiling_tile_card (X : Config n k) {C : Finset (Fin n)}
    {inh T Sp : Finset (Finset (Fin n))} (ht : SeparatorTiling X C inh T Sp)
    (hc : k + 1 ≤ C.card) : ∀ t ∈ T, k + 1 ≤ t.card := by
  induction ht with
  | leaf hs => simpa using hc
  | split hs hw h₁ h₂ ih₁ ih₂ =>
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact ih₁ (child_card_lower X hw) t ht
    · exact ih₂ (child_card_lower X (splitWitness_neg X hw)) t ht

lemma separatorTiling_splits_eq (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : SeparatorTiling X C inh T Sp) : ∀ σ, σ ∈ Sp ↔ SeparatingIn X C σ := by
  induction ht with
  | leaf hs => intro σ; simp [hs σ]
  | @split C τ inh T₁ T₂ Sp₁ Sp₂ g hs hw h₁ h₂ ih₁ ih₂ =>
    intro σ
    constructor
    · intro hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ
      · exact hs
      rcases Finset.mem_union.mp hσ with hσ | hσ
      · have hsc := (ih₁ σ).mp hσ
        have hne : σ ≠ τ := by
          rintro rfl
          exact supporting_not_separating X hgp (child_cut_supporting X hw) hsc
        exact ((child_separating_iff X hgp (splitWitness_empty X hw) hs hne).mp hsc).1
      · have hsc := (ih₂ σ).mp hσ
        have hne : σ ≠ τ := by
          rintro rfl
          exact supporting_not_separating X hgp (child_cut_supporting X (splitWitness_neg X hw)) hsc
        exact ((child_separating_iff X hgp (splitWitness_empty X (splitWitness_neg X hw)) hs hne).mp hsc).1
    · intro hσ
      by_cases he : σ = τ
      · exact Finset.mem_insert.mpr (Or.inl he)
      apply Finset.mem_insert_of_mem
      rcases separating_child_side X hk hgp hw hs hσ with hc | hc
      · exact Finset.mem_union_left _ ((ih₁ σ).mpr
          ((child_separating_iff X hgp (splitWitness_empty X hw) hs he).mpr ⟨hσ, hc⟩))
      · exact Finset.mem_union_right _ ((ih₂ σ).mpr
          ((child_separating_iff X hgp (splitWitness_empty X (splitWitness_neg X hw)) hs he).mpr ⟨hσ, hc⟩))

lemma separatorTiling_card (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : SeparatorTiling X C inh T Sp) : T.card = Sp.card + 1 := by
  classical
  induction ht with
  | leaf hs => simp
  | @split C τ inh T₁ T₂ Sp₁ Sp₂ g hs hw h₁ h₂ ih₁ ih₂ =>
    have hT : Disjoint T₁ T₂ := by
      apply Finset.disjoint_left.mpr
      intro t ht₁ ht₂
      have ht := subset_both_children X (separatorTiling_tile_subset X h₁ t ht₁)
        (separatorTiling_tile_subset X h₂ t ht₂)
      have hc := Finset.card_le_card ht
      have hl := separatorTiling_tile_card X h₁ (child_card_lower X hw) t ht₁
      rw [hw.2.1] at hc
      omega
    have hSp : Disjoint Sp₁ Sp₂ := by
      apply Finset.disjoint_left.mpr
      intro σ hσ₁ hσ₂
      have hs₁ := (separatorTiling_splits_eq X hk hgp h₁ σ).mp hσ₁
      have hs₂ := (separatorTiling_splits_eq X hk hgp h₂ σ).mp hσ₂
      have he : σ = τ := Finset.eq_of_subset_of_card_le (subset_both_children X hs₁.1 hs₂.1)
        (by rw [hs₁.2.1, hw.2.1])
      subst σ
      exact supporting_not_separating X hgp (child_cut_supporting X hw) hs₁
    have hn : τ ∉ Sp₁ ∪ Sp₂ := by
      intro hτ
      rcases Finset.mem_union.mp hτ with hτ | hτ
      · exact supporting_not_separating X hgp (child_cut_supporting X hw)
          ((separatorTiling_splits_eq X hk hgp h₁ τ).mp hτ)
      · exact supporting_not_separating X hgp (child_cut_supporting X (splitWitness_neg X hw))
          ((separatorTiling_splits_eq X hk hgp h₂ τ).mp hτ)
    rw [Finset.card_union_of_disjoint hT, Finset.card_insert_of_notMem hn,
      Finset.card_union_of_disjoint hSp, ih₁, ih₂]
    omega

theorem pieces_ncard (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    {C : Finset (Fin n) | ∃ inh, Piece X C inh}.ncard =
      {τ : Finset (Fin n) | SeparatingIn X Finset.univ τ}.ncard + 1 := by
  obtain ⟨T, Sp, ht⟩ := separatorTiling_exists X hgp Finset.univ ∅ Reached.root
  have hT : {C : Finset (Fin n) | ∃ inh, Piece X C inh} = (T : Set (Finset (Fin n))) := by
    ext C
    constructor
    · rintro ⟨inh, hp⟩
      exact separatorTiling_piece_mem X hk hgp SepReached.root ht hp (Finset.subset_univ _)
    · exact separatorTiling_tile_piece X SepReached.root ht C
  have hSp : {τ : Finset (Fin n) | SeparatingIn X Finset.univ τ} = (Sp : Set (Finset (Fin n))) := by
    ext τ
    exact (separatorTiling_splits_eq X hk hgp ht τ).symm
  rw [hT, hSp, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact separatorTiling_card X hk hgp ht

end Laminar
