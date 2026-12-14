/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillSplits

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma sepReached_reached (X : Config n k) {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hr : SepReached X C inh) : Reached X C inh := by
  induction hr with
  | root => exact Reached.root
  | split hr hs hw ih => exact Reached.split ih hw

lemma sepReached_separator_up (X : Config n k) (hgp : GeneralPosition X)
    {C σ : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hr : SepReached X C inh) (hs : SeparatingIn X C σ) : SeparatingIn X Finset.univ σ := by
  induction hr with
  | root => exact hs
  | @split C inh τ g hr hτ hw ih =>
    have hne : σ ≠ τ := by
      rintro rfl
      exact supporting_not_separating X hgp (child_cut_supporting X hw) hs
    exact ih ((child_separating_iff X hgp (splitWitness_empty X hw) hτ hne).mp hs).1

lemma sepReached_inherited (X : Config n k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh) :
    ∀ σ ∈ inh, SeparatingIn X Finset.univ σ ∧ σ ⊆ C := by
  induction hr with
  | root => simp
  | @split C inh τ g hr hτ hw ih =>
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact ⟨sepReached_separator_up X hgp hr hτ, Finset.subset_union_right⟩
    · obtain ⟨hσ, hc⟩ := Finset.mem_filter.mp hσ
      exact ⟨(ih σ hσ).1, hc⟩

lemma sepReached_separator_iff (X : Config n k) (hgp : GeneralPosition X)
    {C σ : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh) :
    SeparatingIn X C σ ↔ SeparatingIn X Finset.univ σ ∧ σ ⊆ C ∧ σ ∉ inh := by
  classical
  constructor
  · intro hs
    refine ⟨sepReached_separator_up X hgp hr hs, hs.1, ?_⟩
    intro hi
    exact supporting_not_separating X hgp
      (reached_inherited_supporting X (sepReached_reached X hr) σ hi) hs
  · rintro ⟨hs, hc, hi⟩
    induction hr with
    | root => exact hs
    | @split C inh τ g hr hτ hw ih =>
      have hne : σ ≠ τ := fun he => hi (Finset.mem_insert.mpr (Or.inl he))
      have hn : σ ∉ inh := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h, hc⟩))
      exact (child_separating_iff X hgp (splitWitness_empty X hw) hτ hne).mpr
        ⟨ih (hc.trans (childPts_subset X hw)) hn, hc⟩

theorem piece_inh (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hp : Piece X C inh) :
    ∀ σ : Finset (Fin n), σ ∈ inh ↔ SeparatingIn X Finset.univ σ ∧ σ ⊆ C := by
  classical
  intro σ
  constructor
  · exact sepReached_inherited X hgp hp.1 σ
  · rintro ⟨hs, hc⟩
    by_contra hi
    exact hp.2 σ ((sepReached_separator_iff X hgp hp.1).mpr ⟨hs, hc, hi⟩)

lemma child_card_lower (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : k + 1 ≤ (childPts X C τ g).card := by
  classical
  obtain ⟨p, hp, hpg⟩ := hw.2.2.2.1
  have hpτ : p ∉ τ := fun h => hpg.ne' (hw.2.2.1 p h)
  have hh := Finset.card_le_card (Finset.insert_subset
    (Finset.mem_union_left τ (Finset.mem_filter.mpr ⟨hp, hpg⟩))
    (Finset.subset_union_right : τ ⊆ childPts X C τ g))
  simpa [childPts, Finset.card_insert_of_notMem hpτ, hw.2.1] using hh

lemma reached_root_or_card (X : Config n k) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) :
    C = Finset.univ ∨ k + 1 ≤ C.card := by
  cases hr with
  | root => exact Or.inl rfl
  | split hr hw => exact Or.inr (child_card_lower X hw)

lemma separating_of_straddles_child (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C τ σ : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {g f : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hτ : SeparatingIn X C τ) (hσ : SeparatingIn X C σ)
    (hwf : SplitWitness X C ∅ σ f)
    (hp : ∃ p ∈ childPts X C τ g, 0 < f (X p))
    (hn : ∃ q ∈ childPts X C τ g, f (X q) < 0) :
    SeparatingIn X (childPts X C τ g) σ := by
  obtain ⟨p, hp, hpf⟩ := hp
  obtain ⟨q, hq, hqf⟩ := hn
  obtain ⟨y, hy, hyf⟩ := affine_zero_in_interior f (convex_convexHull ℝ _)
    (gp_hull_interior X hgp _ (child_card_lower X hw))
    (subset_convexHull ℝ _ ⟨q, hq, rfl⟩) (subset_convexHull ℝ _ ⟨p, hp, rfl⟩) hqf hpf
  obtain ⟨a, _, hag⟩ := hw.2.2.2.1
  have hyg : 0 < g y := affine_pos_on_interior g (child_hull_nonneg X hw) hag hy
  have hyσ : y ∈ convexHull ℝ (X '' (σ : Set (Fin n))) := by
    rw [← separating_section X hgp hwf hσ]
    exact ⟨labels_hull_mono X (childPts_subset X hw) (interior_subset hy), hyf⟩
  have hne : σ ≠ τ := by
    rintro rfl
    exact hyg.ne' (hull_form_zero X σ g hw.2.2.1 y hyσ)
  apply (child_separating_iff X hgp (splitWitness_empty X hw) hτ hne).mpr
  refine ⟨hσ, ?_⟩
  rcases separating_child_side X hk hgp hw hτ hσ with hs | hs
  · exact hs
  · have hh := child_hull_nonneg X (splitWitness_neg X hw) y (labels_hull_mono X hs hyσ)
    change 0 ≤ -g y at hh
    linarith

lemma sepReached_straddles (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C σ : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {f : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hr : SepReached X C inh) (hσ : SeparatingIn X Finset.univ σ)
    (hwf : SplitWitness X Finset.univ ∅ σ f)
    (hp : ∃ p ∈ C, 0 < f (X p)) (hn : ∃ q ∈ C, f (X q) < 0) : SeparatingIn X C σ := by
  induction hr with
  | root => exact hσ
  | @split C inh τ g hr hτ hw ih =>
    have hp' : ∃ p ∈ C, 0 < f (X p) := by
      obtain ⟨p, hp, hf⟩ := hp; exact ⟨p, childPts_subset X hw hp, hf⟩
    have hn' : ∃ q ∈ C, f (X q) < 0 := by
      obtain ⟨q, hq, hf⟩ := hn; exact ⟨q, childPts_subset X hw hq, hf⟩
    have hs := ih hp' hn'
    exact separating_of_straddles_child X hk hgp hw hτ hs
      ⟨hs.1, hs.2.1, hwf.2.2.1, hp', hn', hwf.2.2.2.2.2⟩ hp hn

lemma piece_one_side (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C σ : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {f : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hp : Piece X C inh) (hσ : SeparatingIn X Finset.univ σ)
    (hwf : SplitWitness X Finset.univ ∅ σ f) :
    (∀ a ∈ C, 0 ≤ f (X a)) ∨ (∀ a ∈ C, f (X a) ≤ 0) := by
  classical
  by_cases hpos : ∃ a ∈ C, 0 < f (X a)
  · left
    intro b hb
    by_contra hn
    exact hp.2 σ (sepReached_straddles X hk hgp hp.1 hσ hwf hpos ⟨b, hb, lt_of_not_ge hn⟩)
  · right
    simpa only [not_exists, not_and, not_lt] using hpos

lemma splitWitness_univ (X : Config n k) {C τ : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) : SplitWitness X Finset.univ ∅ τ g := by
  obtain ⟨p, _, hp⟩ := hw.2.2.2.1
  obtain ⟨q, _, hq⟩ := hw.2.2.2.2.1
  exact ⟨Finset.subset_univ _, hw.2.1, hw.2.2.1, ⟨p, Finset.mem_univ _, hp⟩,
    ⟨q, Finset.mem_univ _, hq⟩, by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩

/-- A spanning common set forces a piece to remain inside every cut cell containing it. -/
lemma piece_subset_of_common (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    {D W : Finset (Fin n)} {inhD : Finset (Finset (Fin n))} (hp : Piece X D inhD)
    (hWC : W ⊆ C) (hWD : W ⊆ D) (hcard : k + 1 ≤ W.card) : D ⊆ C := by
  classical
  induction hr with
  | root => exact Finset.subset_univ _
  | @split C inh τ g hr hτ hw ih =>
    have hDC := ih (hWC.trans (childPts_subset X hw))
    rcases piece_one_side X hk hgp hp (sepReached_separator_up X hgp hr hτ)
      (splitWitness_univ X hw) with hpos | hneg
    · intro a ha
      exact (childPts_mem_iff X hgp hw a).mpr ⟨hDC ha, hpos a ha⟩
    · obtain ⟨p, _, hpg⟩ := hw.2.2.2.1
      have hgne : g ≠ 0 := by intro he; rw [he] at hpg; exact (lt_irrefl 0) hpg
      have hz : W ⊆ Finset.univ.filter (fun a => g (X a) = 0) := by
        intro a ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact le_antisymm (hneg a (hWD ha)) ((childPts_mem_iff X hgp hw a).mp (hWC ha)).2
      have := (Finset.card_le_card hz).trans (gp_zero_card X hgp g hgne)
      omega

lemma piece_eq_of_subset (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C D : Finset (Fin n)} {inh inhD : Finset (Finset (Fin n))}
    (hp : Piece X C inh) (hq : Piece X D inhD) (hs : C ⊆ D) : C = D := by
  apply Finset.Subset.antisymm hs
  rcases reached_root_or_card X (sepReached_reached X hp.1) with he | hc
  · rw [he]; exact Finset.subset_univ _
  · exact piece_subset_of_common X hk hgp hp.1 hq (Finset.Subset.refl _) hs hc

lemma piece_inh_unique (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {C : Finset (Fin n)} {inh inh' : Finset (Finset (Fin n))}
    (hp : Piece X C inh) (hq : Piece X C inh') : inh = inh' := by
  ext σ
  rw [piece_inh X hk hgp hp, piece_inh X hk hgp hq]

end Laminar
