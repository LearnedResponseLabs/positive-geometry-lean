/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotOrderUnique

noncomputable section
namespace Laminar

lemma ColourSlots.slot_of_mem {n t : ℕ} (s : ColourSlots n t) {i : ℕ} (hi : i < t)
    {a : Fin n} (ha : a ∈ s.tile i) : s.slot i (s.type a) = a := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  rw [s.typed i hi]

lemma ColourSlots.common_type_ne_change {n t : ℕ} (s : ColourSlots n t)
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i : ℕ} (hi : i + 1 < t) {a : Fin n}
    (hai : a ∈ s.tile i) (hai' : a ∈ s.tile (i + 1)) : s.type a ≠ v i := by
  apply (hv i hi (s.type a)).mp
  rw [s.slot_of_mem (by omega) hai, s.slot_of_mem hi hai']

lemma ColourSlots.triple_letter {n t : ℕ} (s : ColourSlots n t)
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i : ℕ} (hi : i + 2 < t) (hne : v i ≠ v (i + 1))
    {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ (s.tile i) ∩ (s.tile (i + 1)) ∩ (s.tile (i + 2)))
    (hb : b ∈ (s.tile i) ∩ (s.tile (i + 1)) ∩ (s.tile (i + 2))) :
    colourTypeLetter (s.type a) (s.type b) = colourTypeLetter (v i) (v (i + 1)) := by
  obtain ⟨⟨hai, hai'⟩, hai''⟩ := Finset.mem_inter.mp ha |>.imp_left Finset.mem_inter.mp
  obtain ⟨⟨hbi, hbi'⟩, hbi''⟩ := Finset.mem_inter.mp hb |>.imp_left Finset.mem_inter.mp
  have htypes : s.type a ≠ s.type b := fun he => hab (s.type_injOn (by omega) hai hbi he)
  exact colourTypeLetter_complement _ _ _ _ htypes
    (s.common_type_ne_change v hv (by omega) hai hai')
    (s.common_type_ne_change v hv hi hai' hai'')
    (s.common_type_ne_change v hv (by omega) hbi hbi')
    (s.common_type_ne_change v hv hi hbi' hbi'') hne

lemma ColourSlots.thin_avoids_word {n t : ℕ} (s : ColourSlots n t)
    (h : TetStack Finset.univ s.tiles) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hne : ∀ i, i + 2 < t → v i ≠ v (i + 1)) (k : Fin 3)
    (ht : Thin s.tiles (fun a => colourTypeColour k (s.type a))) :
    ∀ i, i + 2 < t → colourTypeLetter (v i) (v (i + 1)) ≠ k := by
  classical
  intro i hi he
  have h01 : s.tile i ≠ s.tile (i + 1) := by
    intro heq
    have hh := s.tile_injective_of_step v hv (by omega) (by omega) heq
    omega
  have h02 : s.tile i ≠ s.tile (i + 2) := by
    intro heq
    have hh := s.tile_injective_of_step v hv (by omega) hi heq
    omega
  have h12 : s.tile (i + 1) ≠ s.tile (i + 2) := by
    intro heq
    have hh := s.tile_injective_of_step v hv (by omega) hi heq
    omega
  have hc := h.triple_inter_card (s.tile_mem (by omega)) (s.tile_mem (by omega))
    (s.tile_mem hi) h01 h02 h12 (s.step_inter_card v hv (by omega)) (s.step_inter_card v hv hi)
  obtain ⟨a, b, hab, heF⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ s.tile i ∩ s.tile (i + 1) ∩ s.tile (i + 2) := by rw [heF]; simp
  have hb : b ∈ s.tile i ∩ s.tile (i + 1) ∩ s.tile (i + 2) := by rw [heF]; simp
  have hlet := s.triple_letter v hv hi (hne i hi) hab ha hb
  have ham := Finset.mem_inter.mp (Finset.mem_inter.mp ha).1
  have hbm := Finset.mem_inter.mp (Finset.mem_inter.mp hb).1
  have habtype : s.type a ≠ s.type b := fun hh => hab (s.type_injOn (by omega) ham.1 hbm.1 hh)
  have hmono := (colourTypeLetter_mono k (s.type a) (s.type b) habtype).mpr (hlet.trans he)
  have hbound := ht a b hab hmono
  have hsub : ({s.tile i, s.tile (i + 1), s.tile (i + 2)} : Finset (Finset (Fin n))) ⊆
      s.tiles.filter (fun T => a ∈ T ∧ b ∈ T) := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨s.tile_mem (by omega), ham.1, hbm.1⟩
    · exact Finset.mem_filter.mpr ⟨s.tile_mem (by omega), ham.2, hbm.2⟩
    · exact Finset.mem_filter.mpr ⟨s.tile_mem hi, (Finset.mem_inter.mp ha).2, (Finset.mem_inter.mp hb).2⟩
  have hcard := Finset.card_le_card hsub
  have hh : ({s.tile i, s.tile (i + 1), s.tile (i + 2)} : Finset (Finset (Fin n))).card = 3 := by
    simp [h01, h02, h12]
  rw [hh] at hcard
  omega

end Laminar
