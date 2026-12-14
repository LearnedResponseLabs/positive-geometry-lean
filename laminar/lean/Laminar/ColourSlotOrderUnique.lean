/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotChanges
import Laminar.ColourPathUnique

noncomputable section
namespace Laminar

lemma ColourSlots.member_interval {n t : ℕ} (s : ColourSlots n t)
    {i j k : ℕ} (hi : i < t) (hj : j < t) (hk : k < t) (hij : i ≤ j) (hjk : j ≤ k)
    {a : Fin n} (hai : a ∈ s.tile i) (hak : a ∈ s.tile k) : a ∈ s.tile j := by
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hai
  have he : s.slot i l = s.slot k l := (s.slot_mem_tile hi hk l).mp hak
  have hm := s.convex l i j k hij hjk hk he
  exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hm.symm⟩

lemma ColourSlots.tile_injective_of_step {n t : ℕ} (s : ColourSlots n t)
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i j : ℕ} (hi : i < t) (hj : j < t) (he : s.tile i = s.tile j) : i = j := by
  have hn : ∀ i j, i < t → j < t → i < j → s.tile i ≠ s.tile j := by
    intro i j hi hj hij he
    have hm : s.slot i (v i) ∈ s.tile j := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨v i, Finset.mem_univ _, rfl⟩
    have heq := (s.slot_mem_tile hi hj (v i)).mp hm
    have hnext := s.convex (v i) i (i + 1) j (by omega) (by omega) hj heq
    exact (hv i (by omega) (v i)).mp hnext rfl
  rcases lt_trichotomy i j with hij | heq | hji
  · exact False.elim (hn i j hi hj hij he)
  · exact heq
  · exact False.elim (hn j i hj hi hji he.symm)

lemma ColourSlots.tile_mem {n t : ℕ} (s : ColourSlots n t) {i : ℕ} (hi : i < t) :
    s.tile i ∈ s.tiles := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

lemma ColourSlots.nonadjacent_inter {n t : ℕ} (s : ColourSlots n t)
    (h : TetStack Finset.univ s.tiles) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i j : ℕ} (hi : i < t) (hj : j < t) (hij : i + 2 ≤ j) :
    ((s.tile i) ∩ (s.tile j)).card ≠ 3 := by
  classical
  intro hcard
  let F := (s.tile i) ∩ (s.tile j)
  have hmid : F ⊆ s.tile (i + 1) := by
    intro a ha
    exact s.member_interval hi (by omega) hj (by omega) (by omega)
      (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
  have hneq : s.tile i ≠ s.tile (i + 1) ∧ s.tile i ≠ s.tile j ∧ s.tile (i + 1) ≠ s.tile j := by
    refine ⟨?_, ?_, ?_⟩ <;> intro he
    · have he' := s.tile_injective_of_step v hv hi (by omega) he
      omega
    · have he' := s.tile_injective_of_step v hv hi hj he
      omega
    · have he' := s.tile_injective_of_step v hv (by omega) hj he
      omega
  have hsub : ({s.tile i, s.tile (i + 1), s.tile j} : Finset (Finset (Fin n))) ⊆
      s.tiles.filter (fun T => F ⊆ T) := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨s.tile_mem hi, Finset.inter_subset_left⟩
    · exact Finset.mem_filter.mpr ⟨s.tile_mem (by omega), hmid⟩
    · exact Finset.mem_filter.mpr ⟨s.tile_mem hj, Finset.inter_subset_right⟩
  have hc := Finset.card_le_card hsub
  have hm := h.face_multiplicity hcard
  have he : ({s.tile i, s.tile (i + 1), s.tile j} : Finset (Finset (Fin n))).card = 3 := by
    simp [hneq.1, hneq.2.1, hneq.2.2]
  rw [he] at hc
  dsimp [F] at hc
  omega

lemma ColourSlots.adjacent_indices {n t : ℕ} (s : ColourSlots n t)
    (h : TetStack Finset.univ s.tiles) (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i j : ℕ} (hi : i < t) (hj : j < t) (hne : s.tile i ≠ s.tile j)
    (hadj : ((s.tile i) ∩ (s.tile j)).card = 3) : i + 1 = j ∨ j + 1 = i := by
  have hij : i ≠ j := fun he => hne (congrArg s.tile he)
  have h1 := s.nonadjacent_inter h v hv hi hj
  have h2 := s.nonadjacent_inter h v hv hj hi
  rw [Finset.inter_comm] at h2
  by_contra he
  have hcases : i + 2 ≤ j ∨ j + 2 ≤ i := by omega
  rcases hcases with hh | hh
  · exact h1 hh hadj
  · exact h2 hh hadj

lemma ColourSlots.step_inter_card {n t : ℕ} (s : ColourSlots n t)
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    {i : ℕ} (hi : i + 1 < t) : ((s.tile i) ∩ (s.tile (i + 1))).card = 3 := by
  classical
  have he : ((s.tile i) ∩ (s.tile (i + 1))).image s.type = Finset.univ.erase (v i) := by
    ext k
    rw [← s.eq_iff_inter_type (by omega) hi, hv i hi]
    simp
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injOn ((s.type_injOn (by omega)).mono Finset.inter_subset_left)] at hc
  simpa using hc

/-- The same stacked fill has only the two orientations of its slot order. -/
theorem ColourSlots.order_unique {n t : ℕ} (s u : ColourSlots n t)
    (ht : 0 < t) (h : TetStack Finset.univ s.tiles)
    (v w : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hw : ∀ i, i + 1 < t → ∀ k, u.slot i k = u.slot (i + 1) k ↔ k ≠ w i)
    (he : s.tiles = u.tiles) :
    (∀ i, i < t → s.tile i = u.tile i) ∨
      (∀ i, i < t → s.tile i = u.tile (t - 1 - i)) := by
  classical
  let R : Finset (Fin n) → Finset (Fin n) → Prop :=
    fun T U => T ∈ s.tiles ∧ U ∈ s.tiles ∧ T ≠ U ∧ (T ∩ U).card = 3
  have hsym : Symmetric R := by
    intro T U hh
    exact ⟨hh.2.1, hh.1, hh.2.2.1.symm, by simpa [Finset.inter_comm] using hh.2.2.2⟩
  have hthree : ∀ a b c d, R a b → R a c → R a d → b ≠ c → b ≠ d → c ≠ d → False := by
    intro a b c d hab hac had hbc hbd hcd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hab.1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hab.2.1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hac.2.1
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp had.2.1
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hl' := Finset.mem_range.mp hl
    have hij := s.adjacent_indices h v hv hi' hj' hab.2.2.1 hab.2.2.2
    have hik := s.adjacent_indices h v hv hi' hk' hac.2.2.1 hac.2.2.2
    have hil := s.adjacent_indices h v hv hi' hl' had.2.2.1 had.2.2.2
    have hjk : j ≠ k := fun he => hbc (congrArg s.tile he)
    have hjl : j ≠ l := fun he => hbd (congrArg s.tile he)
    have hkl : k ≠ l := fun he => hcd (congrArg s.tile he)
    omega
  apply colour_walk_unique_or_reverse R hsym hthree ht s.tile u.tile
  · intro i j hi hj heq
    exact s.tile_injective_of_step v hv hi hj heq
  · intro i j hi hj heq
    exact u.tile_injective_of_step w hw hi hj heq
  · intro i hi
    refine ⟨s.tile_mem (by omega), s.tile_mem hi, ?_, s.step_inter_card v hv hi⟩
    intro heq
    have hh := s.tile_injective_of_step v hv (by omega) hi heq
    omega
  · intro i hi
    refine ⟨he.symm ▸ u.tile_mem (by omega), he.symm ▸ u.tile_mem hi, ?_, u.step_inter_card w hw hi⟩
    intro heq
    have hh := u.tile_injective_of_step w hw (by omega) hi heq
    omega
  · intro x y hx hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx.2.1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy.2.1
    have hj' := s.adjacent_indices h v hv ht (Finset.mem_range.mp hj) hx.2.2.1 hx.2.2.2
    have hk' := s.adjacent_indices h v hv ht (Finset.mem_range.mp hk) hy.2.2.1 hy.2.2.2
    have hh : j = k := by omega
    exact congrArg s.tile hh
  · have hm : s.tile 0 ∈ u.tiles := he ▸ s.tile_mem ht
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
    exact ⟨j, Finset.mem_range.mp hj, heq⟩

end Laminar
