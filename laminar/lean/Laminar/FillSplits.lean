/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillCover
import Laminar.SeparatorChildren
import Laminar.SeparatorAdmissible

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma supporting_not_separating (X : Config n k) (hgp : GeneralPosition X)
    {C τ : Finset (Fin n)} (hs : SupportingIn X C τ) : ¬ SeparatingIn X C τ := by
  intro ht
  obtain ⟨g, hw, _⟩ := separating_witness X ht
  obtain ⟨_, hc, f, hf, hfp⟩ := hs
  obtain ⟨p, hp, hpg⟩ := hw.2.2.2.1
  obtain ⟨q, hq, hqg⟩ := hw.2.2.2.2.1
  obtain ⟨r, hr⟩ := form_multiple_on X hgp hc f g hf hw.2.2.1 hpg.ne'
  have hpτ : p ∉ τ := fun h => hpg.ne' (hw.2.2.1 p h)
  have hqτ : q ∉ τ := fun h => hqg.ne (hw.2.2.1 q h)
  have hpf := hfp p hp hpτ
  have hqf := hfp q hq hqτ
  rw [hr] at hpf hqf
  change 0 < r * g (X p) at hpf
  change 0 < r * g (X q) at hqf
  have hrp : 0 < r := (mul_pos_iff.mp hpf).resolve_right (by rintro ⟨_, h⟩; linarith) |>.1
  have := mul_neg_of_pos_of_neg hrp hqg
  linarith

lemma child_cut_supporting (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : SupportingIn X (childPts X C τ g) τ := by
  refine ⟨Finset.subset_union_right, hw.2.1, g, hw.2.2.1, ?_⟩
  intro a ha hat
  exact (Finset.mem_filter.mp ((Finset.mem_union.mp ha).resolve_right hat)).2

lemma childPts_mem_iff (X : Config n k) (hgp : GeneralPosition X) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (a : Fin n) :
    a ∈ childPts X C τ g ↔ a ∈ C ∧ 0 ≤ g (X a) := by
  classical
  constructor
  · intro ha
    exact ⟨childPts_subset X hw ha, child_hull_nonneg X hw _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)⟩
  · rintro ⟨ha, hg⟩
    rcases hg.eq_or_lt with hz | hp
    · obtain ⟨p, _, hpg⟩ := hw.2.2.2.1
      have hgne : g ≠ 0 := by intro he; rw [he] at hpg; exact (lt_irrefl 0) hpg
      apply Finset.mem_union_right
      rw [← gp_zero_labels X hgp hw.2.1 g hgne hw.2.2.1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hp⟩)

lemma separating_child_side (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C σ τ : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hτ : SeparatingIn X C τ) (hσ : SeparatingIn X C σ) :
    σ ⊆ childPts X C τ g ∨ σ ⊆ childPts X C τ (-g) := by
  classical
  by_cases hp : ∃ p ∈ σ, 0 < g (X p)
  · obtain ⟨p, hp, hpg⟩ := hp
    left
    intro q hq
    apply (childPts_mem_iff X hgp hw q).mpr
    refine ⟨hσ.1 hq, ?_⟩
    by_contra hn
    exact separating_no_straddle X hk hgp hσ hτ (splitWitness_empty X hw) hp hq hpg (lt_of_not_ge hn)
  · right
    push_neg at hp
    intro q hq
    apply (childPts_mem_iff X hgp (splitWitness_neg X hw) q).mpr
    exact ⟨hσ.1 hq, by change 0 ≤ -g (X q); linarith [hp q hq]⟩

lemma fill_split_separating_cell (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) (hf : Fills X C T) : ∀ τ ∈ Sp, SeparatingIn X C τ := by
  induction ht with
  | leaf h => simp
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    have hs : SeparatingIn X C τ := (separatingIn_iff_section X hk hgp (splitWitness_empty X hw)).mpr
      ((section_iff_cover X (splitWitness_empty X hw)).mpr (fills_split_cover X hw h₁ h₂ hf))
    obtain ⟨hf₁, hf₂⟩ := fills_children X hw h₁ h₂ hf
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact hs
    rcases Finset.mem_union.mp hσ with hσ | hσ
    · have hsc := ih₁ hf₁ σ hσ
      have hne : σ ≠ τ := by
        rintro rfl
        exact supporting_not_separating X hgp (child_cut_supporting X hw) hsc
      exact ((child_separating_iff X hgp (splitWitness_empty X hw) hs hne).mp hsc).1
    · have hsc := ih₂ hf₂ σ hσ
      have hne : σ ≠ τ := by
        rintro rfl
        exact supporting_not_separating X hgp (child_cut_supporting X (splitWitness_neg X hw)) hsc
      exact ((child_separating_iff X hgp (splitWitness_empty X (splitWitness_neg X hw)) hs hne).mp hsc).1

theorem fill_split_separating (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ τ ∈ Sp, SeparatingIn X Finset.univ τ := by
  exact fill_split_separating_cell X (by omega) hgp ht hf

lemma fill_splits_eq_cell (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) (hf : Fills X C T) :
    ∀ τ : Finset (Fin n), τ ∈ Sp ↔ SeparatingIn X C τ := by
  refine fun τ => ⟨fill_split_separating_cell X (by omega) hgp ht hf τ, ?_⟩
  intro hs
  revert hr hf τ hs
  induction ht with
  | leaf h =>
    intro hr hf τ hs
    exact False.elim (h τ (reached_separating_admissible X hgp hr hs))
  | @split C inh τ g T₁ T₂ Sp₁ Sp₂ hw h₁ h₂ ih₁ ih₂ =>
    intro hr hf σ hσ
    have hs := fill_split_separating_cell X (by omega) hgp (Tiling.split hw h₁ h₂) hf τ
      (Finset.mem_insert_self _ _)
    by_cases he : σ = τ
    · exact Finset.mem_insert.mpr (Or.inl he)
    obtain ⟨hf₁, hf₂⟩ := fills_children X hw h₁ h₂ hf
    apply Finset.mem_insert_of_mem
    rcases separating_child_side X hk hgp hw hs hσ with hc | hc
    · apply Finset.mem_union_left
      exact ih₁ (Reached.split hr hw) hf₁ σ
        ((child_separating_iff X hgp (splitWitness_empty X hw) hs he).mpr ⟨hσ, hc⟩)
    · apply Finset.mem_union_right
      exact ih₂ (Reached.split hr (splitWitness_neg X hw)) hf₂ σ
        ((child_separating_iff X hgp (splitWitness_empty X (splitWitness_neg X hw)) hs he).mpr ⟨hσ, hc⟩)

theorem fill_splits_eq (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ τ : Finset (Fin n), τ ∈ Sp ↔ SeparatingIn X Finset.univ τ := by
  exact fill_splits_eq_cell X hk hgp Reached.root ht hf

end Laminar
