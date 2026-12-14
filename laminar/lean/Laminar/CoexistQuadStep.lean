/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistPartial

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_labels_update (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4) (r : Fin n) :
    coexistQuadLabels (Function.update q j r) = insert r ((coexistQuadLabels q).erase (q j)) := by
  ext a
  simp only [mem_coexistQuadLabels, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst i; simp only [Function.update_self] at hi; exact Or.inl hi.symm
    · rw [Function.update_of_ne hij] at hi
      exact Or.inr ⟨fun he => hij (hq (hi.trans he)), i, hi⟩
  · rintro (rfl | ⟨haj, i, hi⟩)
    · exact ⟨j, Function.update_self _ _ _⟩
    · have hij : i ≠ j := fun he => haj (he ▸ hi.symm)
      exact ⟨i, by rwa [Function.update_of_ne hij]⟩

lemma coexist_update_injective (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4) (r : Fin n)
    (hr : r ∉ (coexistQuadLabels q).erase (q j)) : Function.Injective (Function.update q j r) := by
  intro a b he
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · exact hb.symm
    · exfalso
      apply hr
      simp only [Function.update_self, Function.update_of_ne hb] at he
      exact Finset.mem_erase.mpr ⟨fun hh => hb (hq (he.symm.trans hh)),
        mem_coexistQuadLabels.mpr ⟨b, he.symm⟩⟩
  · by_cases hb : b = j
    · subst b
      exfalso
      apply hr
      simp only [Function.update_self, Function.update_of_ne ha] at he
      exact Finset.mem_erase.mpr ⟨fun hh => ha (hq (he.trans hh)),
        mem_coexistQuadLabels.mpr ⟨a, he⟩⟩
    · apply hq
      simpa [Function.update_of_ne ha, Function.update_of_ne hb] using he

lemma coexist_required_old {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    {q : Fin 4 → Fin n} (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (hpq : p ∉ coexistQuadLabels q) : CoexistRequired S K q := by
  refine ⟨hq.1, ?_, ?_⟩
  · intro a ha
    exact (Finset.mem_insert.mp (hq.2.1 ha)).resolve_left (fun he => hpq (he ▸ ha))
  · rcases hq.2.2 with ht | ⟨G, hG, hGq⟩
    · exact Or.inl ((Finset.mem_insert.mp ht).resolve_left (fun he => hpq (he ▸ Finset.mem_insert_self _ _)))
    · rw [colourBoundary_stack h hp hF hu] at hG
      rcases Finset.mem_union.mp hG with hG | hG
      · exact Or.inr ⟨G, Finset.mem_of_mem_erase hG, hGq⟩
      · obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
        have hpF : p ∉ F := fun hh => hp (h.tile_subset U hU (hFU hh))
        exact (hpq (hGq ((colourNewFaces_spec hpF).mp hG).1)).elim

/-- A new constrained quadruple involving the apex is either its tile, an old
boundary facet together with the apex, or a new boundary facet and an old label. -/
lemma coexist_required_cases {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    {q : Fin 4 → Fin n} (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (hpq : p ∈ coexistQuadLabels q) :
    coexistQuadLabels q = insert p F ∨
      (∃ G ∈ colourBoundary K, G ≠ F ∧ coexistQuadLabels q = insert p G) ∨
      ∃ G ∈ colourBoundary (insert (insert p F) K), p ∈ G ∧ G ⊆ insert p F ∧
        G ⊆ coexistQuadLabels q := by
  rcases hq.2.2 with ht | ⟨G, hG, hGq⟩
  · exact Or.inl ((Finset.mem_insert.mp ht).resolve_right
      (fun ht => hp (h.tile_subset _ ht hpq)))
  · have hG' := hG
    rw [colourBoundary_stack h hp hF hu] at hG
    rcases Finset.mem_union.mp hG with hG | hG
    · right; left
      obtain ⟨hGF, hGb⟩ := Finset.mem_erase.mp hG
      obtain ⟨hGc, U, ⟨hU, hGU⟩, _⟩ := mem_colourBoundary.mp hGb
      have hpG : p ∉ G := fun hh => hp (h.tile_subset U hU (hGU hh))
      refine ⟨G, hGb, hGF, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · exact Finset.insert_subset hpq hGq
      · rw [Finset.card_insert_of_notMem hpG, hGc, coexistQuadLabels_card hq.1]
    · right; right
      obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
      have hpF : p ∉ F := fun hh => hp (h.tile_subset U hU (hFU hh))
      obtain ⟨hpG, hGF, _⟩ := (colourNewFaces_spec hpF).mp hG
      exact ⟨G, hG', hpG, hGF, hGq⟩

lemma coexist_update_injective_not_mem (q : Fin 4 → Fin n) (j : Fin 4) (r : Fin n)
    (hr : Function.Injective (Function.update q j r)) : r ∉ (coexistQuadLabels q).erase (q j) := by
  intro hm
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨i, hi⟩ := mem_coexistQuadLabels.mp hm
  have hij : i ≠ j := fun hh => hne (hh ▸ hi.symm)
  apply hij
  apply hr
  simp [Function.update_of_ne hij, hi]

/-- Every nonzero barycenter term of a new orientation is an orientation
already constrained in the earlier fill. -/
lemma coexist_required_replace {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    {q : Fin 4 → Fin n} (hq : CoexistRequired (insert p S) (insert (insert p F) K) q)
    (j : Fin 4) (hj : q j = p) (r : Fin n) (hrF : r ∈ F)
    (hr : Function.Injective (Function.update q j r)) : CoexistRequired S K (Function.update q j r) := by
  obtain ⟨U, ⟨hU, hFU⟩, huniq⟩ := hu
  have hFS := hFU.trans (h.tile_subset U hU)
  have hpF : p ∉ F := fun hh => hp (hFS hh)
  have hrnot := coexist_update_injective_not_mem q j r hr
  rw [hj] at hrnot
  have he := coexist_labels_update q hq.1 j r
  rw [hj] at he
  have hpq : p ∈ coexistQuadLabels q := mem_coexistQuadLabels.mpr ⟨j, hj⟩
  refine ⟨hr, ?_, ?_⟩
  · rw [he]
    apply Finset.insert_subset (hFS hrF)
    intro a ha
    exact (Finset.mem_insert.mp (hq.2.1 (Finset.mem_of_mem_erase ha))).resolve_left
      (Finset.mem_erase.mp ha).1
  · rcases coexist_required_cases h hp hF ⟨U, ⟨hU, hFU⟩, huniq⟩ hq hpq with ht | hcase | hcase
    · exfalso
      apply hrnot
      rw [ht]
      exact Finset.mem_erase.mpr ⟨fun hh => hpF (hh ▸ hrF), Finset.mem_insert_of_mem hrF⟩
    · obtain ⟨G, hG, _, hqG⟩ := hcase
      obtain ⟨_, V, ⟨hV, hGV⟩, _⟩ := mem_colourBoundary.mp hG
      have hpG : p ∉ G := fun hh => hp (h.tile_subset V hV (hGV hh))
      right
      refine ⟨G, hG, ?_⟩
      rw [he, hqG, Finset.erase_insert hpG]
      exact Finset.subset_insert _ _
    · obtain ⟨G, hG, hpG, hGF, hGq⟩ := hcase
      have hGc := (mem_colourBoundary.mp hG).1
      have hsub : G.erase p ⊆ F := by
        intro a ha
        exact (Finset.mem_insert.mp (hGF (Finset.mem_of_mem_erase ha))).resolve_left (Finset.mem_erase.mp ha).1
      have hsubq : G.erase p ⊆ (coexistQuadLabels q).erase p := Finset.erase_subset_erase p hGq
      have hrG : r ∉ G.erase p := fun hh => hrnot (hsubq hh)
      have hFeq : insert r (G.erase p) = F := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hrF hsub)
        rw [Finset.card_insert_of_notMem hrG, Finset.card_erase_of_mem hpG, hGc, hF]
      right
      refine ⟨F, mem_colourBoundary.mpr ⟨hF, U, ⟨hU, hFU⟩, huniq⟩, ?_⟩
      rw [← hFeq, he]
      exact Finset.insert_subset_insert r hsubq

end Laminar
