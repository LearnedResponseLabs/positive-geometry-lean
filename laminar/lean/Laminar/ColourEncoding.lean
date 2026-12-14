/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotSymmetry
import Laminar.ColourWordOrder

noncomputable section
namespace Laminar

lemma ColourSlots.changes_distinct {n t : ℕ} (s : ColourSlots n t)
    (h : TetStack Finset.univ s.tiles) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i) :
    ∀ i, i + 2 < t → v i ≠ v (i + 1) := by
  intro i hi
  have hneq : s.tile i ≠ s.tile (i + 1) ∧ s.tile i ≠ s.tile (i + 2) ∧
      s.tile (i + 1) ≠ s.tile (i + 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he
    · have he' := s.tile_injective_of_step v hv (by omega) (by omega) he
      omega
    · have he' := s.tile_injective_of_step v hv (by omega) hi he
      omega
    · have he' := s.tile_injective_of_step v hv (by omega) hi he
      omega
  have hc := h.triple_inter_card (s.tile_mem (by omega)) (s.tile_mem (by omega))
    (s.tile_mem hi) hneq.1 hneq.2.1 hneq.2.2 (s.step_inter_card v hv (by omega)) (s.step_inter_card v hv hi)
  exact s.consecutive_changes_ne hi hc (v i) (v (i + 1)) (hv i (by omega)) (hv (i + 1) hi)

theorem ColourOrder.exists_encoding {n : ℕ} {A B : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    (o : ColourOrder Finset.univ K A B) :
    ∃ (s : ColourSlots n o.tiles.length) (v : ℕ → Fin 4), s.tiles = K ∧
      (∀ i, ∀ hi : i < o.tiles.length, s.tile i = o.tiles[i]) ∧
      (∀ i, i + 1 < o.tiles.length → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i) ∧
      (∀ i, i + 2 < o.tiles.length → v i ≠ v (i + 1)) := by
  classical
  obtain ⟨f, hf⟩ := h.frame
  obtain ⟨s, htype, hm, hfill⟩ := o.exists_slots h hf
  have halign : ∀ i, ∀ hi : i < o.tiles.length, s.tile i = o.tiles[i] := by
    intro i hi
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      exact hm i hi k
    · rw [h.tile_card _ (o.mem_index i hi)]
      change 4 ≤ (Finset.univ.image (s.slot i)).card
      rw [Finset.card_image_of_injective _ (s.slot_injective hi)]
      simp
  have hex : ∀ i, ∃ c : Fin 4, ∀ hi : i + 1 < o.tiles.length, ∀ k,
      s.slot i k = s.slot (i + 1) k ↔ k ≠ c := by
    intro i
    by_cases hi : i + 1 < o.tiles.length
    · have hI : (s.tile i ∩ s.tile (i + 1)).card = 3 := by
        rw [halign i (by omega), halign (i + 1) hi]
        exact List.isChain_iff_getElem.mp o.adjacent i hi
      obtain ⟨c, hc⟩ := s.exists_change (by omega) hi hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hh => False.elim (hi hh)⟩
  choose v hv using hex
  have hs : TetStack Finset.univ s.tiles := hfill.symm ▸ h
  exact ⟨s, v, hfill, halign, hv, s.changes_distinct hs v hv⟩

theorem ColourSlots.exists_avoided_letter {n t : ℕ} (s : ColourSlots n t)
    (h : TetStack Finset.univ s.tiles) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hc : ∃ c, Balanced s.tiles c ∧ Thin s.tiles c) :
    ∃ k : Fin 3, ∀ i, i + 2 < t → colourTypeLetter (v i) (v (i + 1)) ≠ k := by
  obtain ⟨c, hc, ht⟩ := hc
  obtain ⟨k, he | he⟩ := hc.frame_type h s.frame
  · refine ⟨k, s.thin_avoids_word h v hv (s.changes_distinct h v hv) k ?_⟩
    intro a b hab hh
    apply ht a b hab
    rw [he a (Finset.mem_univ a), he b (Finset.mem_univ b)]
    exact hh
  · refine ⟨k, s.thin_avoids_word h v hv (s.changes_distinct h v hv) k ?_⟩
    intro a b hab hh
    apply ht a b hab
    rw [he a (Finset.mem_univ a), he b (Finset.mem_univ b)]
    exact congrArg Bool.not hh

end Laminar
