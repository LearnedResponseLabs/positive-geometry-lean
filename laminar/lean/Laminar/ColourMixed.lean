/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourMonoCounts

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colourMonoEdges_disjoint (K : Finset (Finset (Fin n))) (c : Fin n → Bool) :
    Disjoint (colourMonoEdges K c true) (colourMonoEdges K c false) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨hc, _, ht⟩ := mem_colourMonoEdges.mp he
  obtain ⟨_, _, hf⟩ := mem_colourMonoEdges.mp hf
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
  have := (ht a ha).symm.trans (hf a ha)
  contradiction

lemma colourMixed_complement (K : Finset (Finset (Fin n))) (c : Fin n → Bool) :
    {e : Finset (Fin n) | e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b} =
      ↑(colourFaces 2 K \ (colourMonoEdges K c true ∪ colourMonoEdges K c false)) := by
  classical
  ext e
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union, mem_colourFaces, mem_colourMonoEdges,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨hec, heK, a, ha, b, hb, hab⟩
    refine ⟨⟨hec, heK⟩, ?_⟩
    rintro (⟨_, _, hc⟩ | ⟨_, _, hc⟩)
    · exact hab ((hc a ha).trans (hc b hb).symm)
    · exact hab ((hc a ha).trans (hc b hb).symm)
  · rintro ⟨⟨hec, heK⟩, hn⟩
    refine ⟨hec, heK, ?_⟩
    by_contra! hh
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    cases hv : c a with
    | false => exact hn (Or.inr ⟨hec, heK, fun b hb => (hh b hb a ha).trans hv⟩)
    | true => exact hn (Or.inl ⟨hec, heK, fun b hb => (hh b hb a ha).trans hv⟩)

theorem mixed_edge_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) :
    {e : Finset (Fin n) | e.card = 2 ∧ (∃ T ∈ K, e ⊆ T) ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b}.ncard = 2 * n - 4 := by
  classical
  rw [colourMixed_complement, Set.ncard_coe_finset]
  have hsub : colourMonoEdges K c true ∪ colourMonoEdges K c false ⊆ colourFaces 2 K := by
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint (colourMonoEdges_disjoint K c)]
  have he := h.edge_card
  have ht := h.monoEdges_card hc true
  have hf := h.monoEdges_card hc false
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun a => c a = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at he hs
  omega

end Laminar
