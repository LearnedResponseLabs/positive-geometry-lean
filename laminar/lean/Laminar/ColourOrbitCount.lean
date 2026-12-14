/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

noncomputable section
namespace Laminar

lemma colour_involution_orbit_card {α : Type*} [LinearOrder α] (s : Finset α) (f : α → α)
    (hf : Function.Involutive f) (hs : ∀ a ∈ s, f a ∈ s) :
    (s.image fun a => ({a, f a} : Set α)).card * 2 = s.card + (s.filter fun a => f a = a).card := by
  classical
  let R := s.filter fun a => a ≤ f a
  let L := s.filter fun a => a < f a
  let H := s.filter fun a => f a < a
  let E := s.filter fun a => f a = a
  have hLH : L.card = H.card := by
    apply Finset.card_bij (fun a _ => f a)
    · intro a ha
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hs a ha, by simpa [hf a] using hlt⟩
    · intro a ha b hb he
      exact hf.injective he
    · intro a ha
      obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
      exact ⟨f a, Finset.mem_filter.mpr ⟨hs a ha, by simpa [hf a] using hlt⟩, hf a⟩
  have hpart : R.card + H.card = s.card := by
    simpa only [R, H, not_le] using Finset.card_filter_add_card_filter_not (s := s) (fun a => a ≤ f a)
  have hpartR : L.card + E.card = R.card := by
    have hlow : (R.filter fun a => a < f a) = L := by
      ext a
      simp only [R, L, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
    have heq : (R.filter fun a => ¬ a < f a) = E := by
      ext a
      simp only [R, E, Finset.mem_filter, not_lt]
      exact ⟨fun h => ⟨h.1.1, le_antisymm h.2 h.1.2⟩, fun h => ⟨⟨h.1, h.2.ge⟩, h.2.le⟩⟩
    simpa only [hlow, heq] using Finset.card_filter_add_card_filter_not (s := R) (fun a => a < f a)
  have himage : (R.image fun a => ({a, f a} : Set α)) = s.image fun a => ({a, f a} : Set α) := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · intro O hO
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hO
      by_cases hle : a ≤ f a
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hle⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨f a, Finset.mem_filter.mpr ⟨hs a ha, ?_⟩, ?_⟩
        · simpa [hf a] using (le_of_not_ge hle)
        · rw [hf a, Set.pair_comm]
  have hinj : Set.InjOn (fun a => ({a, f a} : Set α)) R := by
    intro a ha b hb he
    have haR := (Finset.mem_filter.mp ha).2
    have hbR := (Finset.mem_filter.mp hb).2
    change ({a, f a} : Set α) = {b, f b} at he
    have ham : a ∈ ({b, f b} : Set α) := he ▸ (by simp : a ∈ ({a, f a} : Set α))
    rcases Set.mem_insert_iff.mp ham with heq | heq
    · exact heq
    · have heq : a = f b := Set.mem_singleton_iff.mp heq
      have hab : f a = b := by rw [heq, hf b]
      exact le_antisymm (by simpa [hab] using haR) (by simpa [← heq] using hbR)
  rw [← himage, Finset.card_image_iff.mpr hinj]
  change R.card * 2 = s.card + E.card
  omega

end Laminar
