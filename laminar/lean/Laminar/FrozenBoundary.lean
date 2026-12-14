/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenPieces
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

/-- A facet of a halfspace section other than the cut facet is an old supporting facet. -/
lemma frozen_child_supporting_parent (X : Config n k) (hgp : GeneralPosition X)
    {C τ F : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh τ g) (hs : SeparatingIn X C τ)
    (hF : SupportingIn X (childPts X C τ g) F) (hne : F ≠ τ) : SupportingIn X C F := by
  obtain ⟨b, hb, hbg⟩ := hw.2.2.2.1
  have hg : g ≠ 0 := by intro he; rw [he] at hbg; exact (lt_irrefl 0) hbg
  obtain ⟨a, ha, hag⟩ : ∃ a ∈ F, 0 < g (X a) := by
    by_contra! hn
    apply hne
    apply Finset.eq_of_subset_of_card_le ?_ (by rw [hF.2.1, hw.2.1])
    intro a ha
    have hnon := (childPts_mem_iff X hgp hw a).mp (hF.1 ha) |>.2
    rw [← gp_zero_labels X hgp hw.2.1 g hg hw.2.2.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hn a ha) hnon⟩
  obtain ⟨f, hf, hpos⟩ := hF.2.2
  have hnon : ∀ z ∈ convexHull ℝ (X '' (childPts X C τ g : Set (Fin n))), 0 ≤ f z := by
    apply hull_nonneg_form
    intro c hc
    by_cases hcF : c ∈ F
    · exact (hf c hcF).ge
    · exact (hpos c hc hcF).le
  have hfC : ∀ c ∈ C, 0 ≤ f (X c) := by
    intro c hc
    by_contra hn
    have hfc : f (X c) < 0 := lt_of_not_ge hn
    have hgc : g (X c) < 0 := by
      by_contra hgc
      have hchild := (childPts_mem_iff X hgp hw c).mpr ⟨hc, le_of_not_gt hgc⟩
      exact (not_lt_of_ge (hnon _ (subset_convexHull ℝ _ ⟨c, hchild, rfl⟩))) hfc
    let d := g (X a) - g (X c)
    let u := -g (X c) / d
    let v := g (X a) / d
    have hd : 0 < d := by dsimp [d]; linarith
    have hu : 0 < u := div_pos (neg_pos.mpr hgc) hd
    have hv : 0 < v := div_pos hag hd
    have huv : u + v = 1 := by
      dsimp [u, v]
      rw [← add_div, neg_add_eq_sub]
      exact div_self hd.ne'
    let z := u • X a + v • X c
    have hz : z ∈ convexHull ℝ (X '' (C : Set (Fin n))) :=
      (convex_convexHull ℝ (X '' (C : Set (Fin n)))) (subset_convexHull ℝ _ ⟨a, childPts_subset X hw (hF.1 ha), rfl⟩)
        (subset_convexHull ℝ _ ⟨c, hc, rfl⟩) hu.le hv.le huv
    have hzg : g z = 0 := by
      rw [affine_combo g _ _ u v huv]
      dsimp [u, v, d]; field_simp; ring
    have hzf : f z < 0 := by
      rw [affine_combo f _ _ u v huv, hf a ha, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hv hfc
    have hchild : z ∈ convexHull ℝ (X '' (childPts X C τ g : Set (Fin n))) := by
      rw [child_hull_eq_halfspace X (splitWitness_empty X hw) (separating_section X hgp (splitWitness_empty X hw) hs)]
      exact ⟨hz, hzg.ge⟩
    exact (not_lt_of_ge (hnon z hchild)) hzf
  obtain ⟨q, hq, hqF⟩ := supporting_extra_label X (child_card_lower X hw) hF
  have hfn : f ≠ 0 := by intro he; have hh := hpos q hq hqF; rw [he] at hh; exact (lt_irrefl 0) hh
  refine ⟨hF.1.trans (childPts_subset X hw), hF.2.1, f, hf, ?_⟩
  intro c hc hcF
  apply lt_of_le_of_ne (hfC c hc)
  intro he
  apply hcF
  rw [← gp_zero_labels X hgp hF.2.1 f hfn hf]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩

lemma frozen_reached_facets (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hr : SepReached X C inh)
    (hF : SupportingIn X C F) : SupportingIn X Finset.univ F ∨ F ∈ inh := by
  induction hr with
  | root => exact Or.inl hF
  | @split C inh τ g hr hs hw ih =>
    by_cases he : F = τ
    · exact Or.inr (Finset.mem_insert.mpr (Or.inl he))
    rcases ih (frozen_child_supporting_parent X hgp hw hs hF he) with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h, hF.1⟩))

lemma frozen_simplex_facet_supporting (X : Config n k) (hgp : GeneralPosition X)
    {T A F : Finset (Fin n)} (hT : T.card = k + 1) (hFT : F ⊆ T) (hF : F.card = k)
    (hin : ∀ a ∈ A, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    SupportingIn X (T ∪ A) F := by
  obtain ⟨q, hq, hqF⟩ : ∃ q ∈ T, q ∉ F := by
    by_contra! hn
    have := Finset.card_le_card hn
    omega
  have he := frozen_facet_erase hT hFT hF hq hqF
  obtain ⟨f, hfq, hf⟩ := frozen_simplex_coord X hgp hT hq
  refine ⟨hFT.trans Finset.subset_union_left, hF, f, ?_, ?_⟩
  · intro a ha
    exact hf a (hFT ha) (fun he => hqF (he ▸ ha))
  · intro a ha haF
    rcases Finset.mem_union.mp ha with ha | ha
    · have haq : a = q := by
        by_contra hn
        exact haF (he ▸ Finset.mem_erase.mpr ⟨hn, ha⟩)
      rw [haq, hfq]; norm_num
    · exact frozen_coord_pos X f hfq hf (hin a ha)

theorem stacked_interior_piece_inh (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T : Finset (Fin n)} (hT : T ∈ K) {inh : Finset (Finset (Fin n))} (hp : Piece X (T ∪ interiorPts X V T) inh)
    (F : Finset (Fin n)) :
    F ∈ inh ↔ F ⊆ T ∧ F.card = k ∧ ¬ SupportingIn X Finset.univ F := by
  constructor
  · intro hF
    obtain ⟨hs, hFC⟩ := (piece_inh X hk hgp hp F).mp hF
    have hFV := frozen_separator_subset X (Finset.subset_univ _) (frozen_stacked_hull X hK hV) hs
    refine ⟨?_, hs.2.1, fun hh => supporting_not_separating X hgp hh hs⟩
    intro a ha
    rcases Finset.mem_union.mp (hFC ha) with h | h
    · exact h
    · exact ((Finset.mem_filter.mp h).2.1 (hFV ha)).elim
  · rintro ⟨hFT, hc, hn⟩
    have hsup := frozen_simplex_facet_supporting X hgp (stacking_tile_card X hK T hT) hFT hc
      (fun a (ha : a ∈ interiorPts X V T) => (Finset.mem_filter.mp ha).2.2)
    exact (frozen_reached_facets X hgp hp.1 hsup).resolve_left hn

end Laminar
