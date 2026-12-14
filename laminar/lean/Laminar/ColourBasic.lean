/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.tile_subset {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : ∀ T ∈ K, T ⊆ S := by
  induction h with
  | tile hc => simp
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, _⟩ := hu
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact Finset.insert_subset_insert _ (hFU.trans (ih U hUK))
    · exact (ih T hT).trans (Finset.subset_insert _ _)

lemma TetStack.tile_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : ∀ T ∈ K, T.card = 4 := by
  induction h with
  | tile hc => simpa using hc
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, _⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · simp [Finset.card_insert_of_notMem hpF, hF]
    · exact ih T hT

lemma TetStack.nonempty {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : K.Nonempty := by
  cases h with
  | tile _ => exact Finset.singleton_nonempty _
  | stack _ _ _ _ => exact Finset.insert_nonempty _ _

lemma TetStack.card_lower {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : 4 ≤ S.card := by
  obtain ⟨T, hT⟩ := h.nonempty
  simpa [h.tile_card T hT] using Finset.card_le_card (h.tile_subset T hT)

lemma TetStack.card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : K.card + 3 = S.card := by
  induction h with
  | tile hc => simp [hc]
  | @stack S F K p h hp hF hu ih =>
    have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem hp]
    omega

lemma TetStack.support {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : ∀ a ∈ S, ∃ T ∈ K, a ∈ T := by
  induction h with
  | tile hc => intro a ha; exact ⟨_, by simp, ha⟩
  | @stack S F K p h hp hF hu ih =>
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨insert a F, by simp, by simp⟩
    · obtain ⟨T, hT, haT⟩ := ih a ha
      exact ⟨T, Finset.mem_insert_of_mem hT, haT⟩

lemma Balanced.filter_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hc : Balanced K c) (h : TetStack S K) (col : Bool) {T : Finset (Fin n)} (hT : T ∈ K) :
    (T.filter fun a => c a = col).card = 2 := by
  classical
  cases col with
  | true => exact hc T hT
  | false =>
    have he := Finset.card_filter_add_card_filter_not (s := T) (fun a => c a = true)
    have ht := hc T hT
    have h4 := h.tile_card T hT
    simp only [Bool.not_eq_true] at he
    omega

theorem balanced_not {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K) {c : Fin n → Bool}
    (hc : Balanced K c) : Balanced K fun a => !c a := by
  intro T hT
  simpa using hc.filter_card h false hT

theorem spine_balanced {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K) {a b : Fin n}
    (hs : IsSpine K a b) : Balanced K fun x => decide (x = a ∨ x = b) := by
  classical
  intro T hT
  have he : (T.filter fun x => decide (x = a ∨ x = b) = true) = {a, b} := by
    ext x
    simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.right
    · intro hx
      exact ⟨by rcases hx with rfl | rfl; exact (hs.2 T hT).1; exact (hs.2 T hT).2, hx⟩
  rw [he, Finset.card_pair hs.1]

theorem class_two_iff_spine {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) (col : Bool) :
    {a | c a = col}.ncard = 2 ↔ ∃ a b, IsSpine K a b ∧ {x | c x = col} = {a, b} := by
  classical
  constructor
  · intro htwo
    obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp htwo
    refine ⟨a, b, ⟨hab, ?_⟩, he⟩
    intro T hT
    have hsub : (T.filter fun x => c x = col) ⊆ {a, b} := by
      intro x hx
      have hh : x ∈ ({a, b} : Set (Fin n)) := he ▸ (Finset.mem_filter.mp hx).2
      simpa using hh
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair hab, hc.filter_card h col hT])
    constructor
    · exact (Finset.filter_subset _ _) (heq.symm ▸ (show a ∈ ({a, b} : Finset (Fin n)) by simp))
    · exact (Finset.filter_subset _ _) (heq.symm ▸ (show b ∈ ({a, b} : Finset (Fin n)) by simp))
  · rintro ⟨a, b, hs, he⟩
    exact Set.ncard_eq_two.mpr ⟨a, b, hs.1, he⟩

end Laminar
