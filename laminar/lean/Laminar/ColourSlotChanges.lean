/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourOrderedSlots
import Laminar.ColourChangeWords

noncomputable section
namespace Laminar

def ColourSlots.tile {n t : ℕ} (s : ColourSlots n t) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.image (s.slot i)

lemma ColourSlots.slot_injective {n t : ℕ} (s : ColourSlots n t) {i : ℕ} (hi : i < t) :
    Function.Injective (s.slot i) := by
  intro k l he
  simpa only [s.typed i hi] using congrArg s.type he

lemma ColourSlots.type_injOn {n t : ℕ} (s : ColourSlots n t) {i : ℕ} (hi : i < t) :
    Set.InjOn s.type (s.tile i : Set (Fin n)) := by
  intro a ha b hb he
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hb
  rw [s.typed i hi, s.typed i hi] at he
  rw [he]

lemma ColourSlots.frame {n t : ℕ} (s : ColourSlots n t) : ColourFrame s.tiles s.type := by
  intro T hT
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
  exact s.type_injOn (Finset.mem_range.mp hi)

lemma ColourSlots.slot_mem_tile {n t : ℕ} (s : ColourSlots n t)
    {i j : ℕ} (hi : i < t) (hj : j < t) (k : Fin 4) :
    s.slot i k ∈ s.tile j ↔ s.slot i k = s.slot j k := by
  constructor
  · intro hm
    obtain ⟨l, _, he⟩ := Finset.mem_image.mp hm
    have hl : l = k := by
      simpa only [s.typed j hj, s.typed i hi] using congrArg s.type he
    subst l
    exact he.symm
  · intro he
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he.symm⟩

lemma ColourSlots.eq_iff_inter_type {n t : ℕ} (s : ColourSlots n t)
    {i j : ℕ} (hi : i < t) (hj : j < t) (k : Fin 4) :
    s.slot i k = s.slot j k ↔ k ∈ ((s.tile i) ∩ (s.tile j)).image s.type := by
  constructor
  · intro he
    apply Finset.mem_image.mpr
    refine ⟨s.slot i k, Finset.mem_inter.mpr ⟨?_, ?_⟩, s.typed i hi k⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he.symm⟩
  · intro hm
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).1
    have hl : l = k := by simpa only [s.typed i hi] using he
    subst l
    obtain ⟨l, _, hel⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
    have hl : l = k := by
      simpa only [s.typed i hi, s.typed j hj] using congrArg s.type hel
    subst l
    exact hel.symm

lemma ColourSlots.exists_change {n t : ℕ} (s : ColourSlots n t)
    {i j : ℕ} (hi : i < t) (hj : j < t) (hI : ((s.tile i) ∩ (s.tile j)).card = 3) :
    ∃ c : Fin 4, ∀ k, (s.slot i k = s.slot j k ↔ k ≠ c) := by
  classical
  let I := ((s.tile i) ∩ (s.tile j)).image s.type
  have hc : I.card = 3 := by
    rw [Finset.card_image_of_injOn ((s.type_injOn hi).mono Finset.inter_subset_left), hI]
  have hcc : Iᶜ.card = 1 := by simp [Finset.card_compl, hc]
  obtain ⟨c, he⟩ := Finset.card_eq_one.mp hcc
  refine ⟨c, ?_⟩
  intro k
  rw [s.eq_iff_inter_type hi hj]
  change k ∈ I ↔ k ≠ c
  have hm : k ∉ I ↔ k = c := by
    have hh := Finset.ext_iff.mp he k
    simpa using hh
  exact not_iff_not.mp (by simpa using hm)

lemma ColourSlots.consecutive_changes_ne {n t : ℕ} (s : ColourSlots n t)
    {i : ℕ} (hi : i + 2 < t)
    (hI : ((s.tile i) ∩ (s.tile (i + 1)) ∩ (s.tile (i + 2))).card = 2)
    (c d : Fin 4)
    (hc : ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ c)
    (hd : ∀ k, s.slot (i + 1) k = s.slot (i + 2) k ↔ k ≠ d) : c ≠ d := by
  classical
  intro he
  subst d
  let Q := (Finset.univ.erase c).image (s.slot (i + 1))
  have hQ : Q.card = 3 := by
    rw [Finset.card_image_of_injective _ (s.slot_injective (by omega))]
    simp
  have hsub : Q ⊆ (s.tile i) ∩ (s.tile (i + 1)) ∩ (s.tile (i + 2)) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (hc k).mpr hkc⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ((hd k).mpr hkc).symm⟩
  have hb := Finset.card_le_card hsub
  omega

end Laminar
