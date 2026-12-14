/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFill
import Laminar.FillCounting

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma inherited_child_side (X : Config n k) (hgp : GeneralPosition X)
    {C F τ : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hr : Reached X C inh)
    (hw : SplitWitness X C inh τ g) (hF : F ∈ inh) :
    F ⊆ childPts X C τ g ∨ F ⊆ childPts X C τ (-g) := by
  classical
  have hFC := (reached_inherited_supporting X hr F hF).1
  by_cases hp : ∃ p ∈ F, 0 < g (X p)
  · left
    obtain ⟨p, hp, hpg⟩ := hp
    intro a ha
    apply (childPts_mem_iff X hgp hw a).mpr
    refine ⟨hFC ha, ?_⟩
    by_contra hn
    obtain ⟨y, hy, hgy⟩ := affine_zero_in_intrinsicInterior g (convex_convexHull ℝ (X '' (F : Set (Fin n))))
      (subset_convexHull ℝ _ ⟨a, ha, rfl⟩) (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
      (lt_of_not_ge hn) hpg
    exact hw.2.2.2.2.2 F hF y hy hgy
  · right
    push_neg at hp
    intro a ha
    apply (childPts_mem_iff X hgp (splitWitness_neg X hw) a).mpr
    exact ⟨hFC ha, neg_nonneg.mpr (hp a ha)⟩

lemma tiling_inherited_carrier (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) (hF : F ∈ inh) :
    ∃ t ∈ T, F ⊆ t := by
  induction ht with
  | leaf h => exact ⟨_, Finset.mem_singleton_self _, (reached_inherited_supporting X hr F hF).1⟩
  | split hw h₁ h₂ ih₁ ih₂ =>
    rcases inherited_child_side X hgp hr hw hF with hside | hside
    · obtain ⟨t, ht, hFt⟩ := ih₁ (Reached.split hr hw)
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF, hside⟩))
      exact ⟨t, Finset.mem_union_left _ ht, hFt⟩
    · obtain ⟨t, ht, hFt⟩ := ih₂ (Reached.split hr (splitWitness_neg X hw))
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hF, hside⟩))
      exact ⟨t, Finset.mem_union_right _ ht, hFt⟩

lemma tiling_split_carriers (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp)
    (hcard : ∀ t ∈ T, k + 1 ≤ t.card) :
    ∀ τ ∈ Sp, τ.card = k ∧ ∃ s₁ ∈ T, ∃ s₂ ∈ T, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  induction ht with
  | leaf h => simp
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with he | hσ
    · subst σ
      obtain ⟨s₁, hs₁, hτ₁⟩ := tiling_inherited_carrier X hgp (Reached.split hr hw) h₁
        (Finset.mem_insert_self _ _)
      obtain ⟨s₂, hs₂, hτ₂⟩ := tiling_inherited_carrier X hgp
        (Reached.split hr (splitWitness_neg X hw)) h₂ (Finset.mem_insert_self _ _)
      refine ⟨hw.2.1, s₁, Finset.mem_union_left _ hs₁, s₂, Finset.mem_union_right _ hs₂, ?_, hτ₁, hτ₂⟩
      intro he
      have hsub := subset_both_children X (tiling_tile_subset X h₁ s₁ hs₁)
        (he.symm ▸ tiling_tile_subset X h₂ s₂ hs₂)
      have := Finset.card_le_card hsub
      have := hcard s₁ (Finset.mem_union_left _ hs₁)
      have := hw.2.1
      omega
    · rcases Finset.mem_union.mp hσ with hσ | hσ
      · obtain ⟨hc, a, ha, b, hb, hn, hσa, hσb⟩ := ih₁ (Reached.split hr hw)
          (fun t ht => hcard t (Finset.mem_union_left _ ht)) σ hσ
        exact ⟨hc, a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hn, hσa, hσb⟩
      · obtain ⟨hc, a, ha, b, hb, hn, hσa, hσb⟩ := ih₂ (Reached.split hr (splitWitness_neg X hw))
          (fun t ht => hcard t (Finset.mem_union_right _ ht)) σ hσ
        exact ⟨hc, a, Finset.mem_union_right _ ha, b, Finset.mem_union_right _ hb, hn, hσa, hσb⟩

lemma tiling_shared_facet_split (X : Config n k)
    {C τ : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hc : τ.card = k)
    {a b : Finset (Fin n)} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (hτa : τ ⊆ a) (hτb : τ ⊆ b) : τ ∈ Sp := by
  induction ht with
  | leaf h => simp only [Finset.mem_singleton] at ha hb; exact False.elim (hne (ha.trans hb.symm))
  | split hw h₁ h₂ ih₁ ih₂ =>
    apply Finset.mem_insert.mpr
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact Or.inr (Finset.mem_union_left _ (ih₁ ha hb))
    · exact Or.inl (Finset.eq_of_subset_of_card_le
        (subset_both_children X (hτa.trans (tiling_tile_subset X h₁ a ha))
          (hτb.trans (tiling_tile_subset X h₂ b hb))) (by rw [hc, hw.2.1]))
    · exact Or.inl (Finset.eq_of_subset_of_card_le
        (subset_both_children X (hτb.trans (tiling_tile_subset X h₁ b hb))
          (hτa.trans (tiling_tile_subset X h₂ a ha))) (by rw [hc, hw.2.1]))
    · exact Or.inr (Finset.mem_union_right _ (ih₂ ha hb))

theorem stacking_separators (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (τ : Finset (Fin n)) :
    SeparatingIn X Finset.univ τ ↔
      τ.card = k ∧ ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  obtain ⟨Sp, ht, hf⟩ := stacking_fill X hgp h
  have hs := separatorTiling_splits_eq X hk hgp
    (fill_separatorTiling X hk hgp Reached.root ht hf) τ
  constructor
  · intro hτ
    exact tiling_split_carriers X hgp Reached.root ht
      (fun t ht => by rw [stacking_tile_card X h t ht]) τ (hs.mpr hτ)
  · rintro ⟨hc, a, ha, b, hb, hn, hτa, hτb⟩
    exact hs.mp (tiling_shared_facet_split X ht hc ha hb hn hτa hτb)

end Laminar
