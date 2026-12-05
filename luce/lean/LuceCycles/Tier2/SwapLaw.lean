-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.MatchingEvents

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LuceCycles.Tier2

variable {n : ℕ} {G H : PartialGraph n} {rows slots : Finset (Fin n)} {π : Perm (Fin n)}
variable {i i' j j' : Fin n}

theorem swap_mem_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a b x : α}
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s) : swap a b x ∈ s := by
  by_cases hxa : x = a
  · simpa [hxa] using hb
  by_cases hxb : x = b
  · simpa [hxb] using ha
  rwa [swap_apply_of_ne_of_ne hxa hxb]

theorem row_exchange_completion (hπ : π ∈ completions G)
    (hi : FreeLabel G i) (hi' : FreeLabel G i') :
    π * swap i i' ∈ completions G := by
  intro a b hab
  have hai : a ≠ i := by rintro rfl; rw [hi] at hab; cases hab
  have hai' : a ≠ i' := by rintro rfl; rw [hi'] at hab; cases hab
  simpa [mul_apply, swap_apply_of_ne_of_ne hai hai'] using hπ _ _ hab

theorem slot_exchange_completion (hπ : π ∈ completions G)
    (hj : FreeSlot G j) (hj' : FreeSlot G j') :
    swap j j' * π ∈ completions G := by
  intro a b hab
  have hbj : b ≠ j := fun h => hj a (h ▸ hab)
  have hbj' : b ≠ j' := fun h => hj' a (h ▸ hab)
  simp [mul_apply, hπ _ _ hab, swap_apply_of_ne_of_ne hbj hbj']

theorem row_exchange_support (hπ : π ∈ blockSupport G rows slots)
    (hi : i ∈ rows) (hi' : i' ∈ rows) (hGi : FreeLabel G i) (hGi' : FreeLabel G i') :
    π * swap i i' ∈ blockSupport G rows slots := by
  refine ⟨row_exchange_completion hπ.1 hGi hGi', ?_⟩
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact block_image hπ (swap_mem_of_mem hi hi' ha)
  · intro hb
    have him : b ∈ π '' (rows : Set (Fin n)) := by rwa [hπ.2]
    obtain ⟨a, ha, rfl⟩ := him
    exact ⟨swap i i' a, swap_mem_of_mem hi hi' ha, by simp [mul_apply]⟩

theorem slot_exchange_support (hπ : π ∈ blockSupport G rows slots)
    (hj : j ∈ slots) (hj' : j' ∈ slots) (hGj : FreeSlot G j) (hGj' : FreeSlot G j') :
    swap j j' * π ∈ blockSupport G rows slots := by
  refine ⟨slot_exchange_completion hπ.1 hGj hGj', ?_⟩
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact swap_mem_of_mem hj hj' (block_image hπ ha)
  · intro hb
    have him : swap j j' b ∈ π '' (rows : Set (Fin n)) := by
      rw [hπ.2]
      exact swap_mem_of_mem hj hj' hb
    obtain ⟨a, ha, he⟩ := him
    exact ⟨a, ha, by simp [mul_apply, he]⟩

theorem chance_ratio_of_atoms {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ]
    {S U V : Set α} (hS : SupportedBy μ S) {K l : ℝ} (hK : 0 ≤ K)
    (hatoms : ∀ x ∈ S, l ≤ chance μ {x} ∧ chance μ {x} ≤ K * l)
    (hc : (S ∩ U).ncard = (S ∩ V).ncard) :
    RatioBound K (chance μ U) (chance μ V) := by
  classical
  have hmass (E : Set α) : (S ∩ E).ncard * l ≤ chance μ E ∧
      chance μ E ≤ K * ((S ∩ E).ncard * l) := by
    have hsum : chance μ E = ∑ x ∈ (S ∩ E).toFinite.toFinset, chance μ {x} := by
      rw [← chance_inter_support hS E, Set.inter_comm, chance_sum]
    rw [hsum, Set.ncard_eq_toFinset_card (S ∩ E) (S ∩ E).toFinite]
    constructor
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx => (hatoms x (((S ∩ E).toFinite.mem_toFinset.1 hx).1)).1
    · rw [mul_left_comm K, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx => (hatoms x (((S ∩ E).toFinite.mem_toFinset.1 hx).1)).2
  obtain ⟨hU₁, hU₂⟩ := hmass U
  obtain ⟨hV₁, hV₂⟩ := hmass V
  rw [hc] at hU₁ hU₂
  exact ⟨hU₂.trans (mul_le_mul_of_nonneg_left hV₁ hK), hV₂.trans (mul_le_mul_of_nonneg_left hU₁ hK)⟩

theorem involutive_bijOn {α : Type*} {f : α → α} (hf : Function.Involutive f)
    {U V : Set α} (hUV : MapsTo f U V) (hVU : MapsTo f V U) : BijOn f U V :=
  ⟨hUV, hf.injective.injOn, fun x hx => ⟨f x, hVU hx, hf x⟩⟩

theorem switch_of_atom_bounds {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {K l : ℝ} (hK : 0 ≤ K) (hS : SupportedBy μ (blockSupport G rows slots))
    (hatoms : ∀ π ∈ blockSupport G rows slots,
      l ≤ chance μ {π} ∧ chance μ {π} ≤ K * l) :
    SwitchBound μ G rows slots K := by
  intro H _ hpos
  let S := blockSupport G rows slots
  let fiber (i j : Fin n) := {π : Perm (Fin n) | π i = j} ∩ completions H
  have hcompare (i j i' j' : Fin n)
      (hc : (S ∩ fiber i j).ncard = (S ∩ fiber i' j').ncard) :
      RatioBound K (given μ {π | π i = j} (completions H))
        (given μ {π | π i' = j'} (completions H)) := by
    have h := chance_ratio_of_atoms hS hK hatoms hc
    unfold RatioBound given
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos, div_le_div_iff_of_pos_right hpos]
    exact h
  constructor
  · intro i _ _ _ j hj hGj hHj j' hj' hGj' hHj'
    apply hcompare
    let f (π : Perm (Fin n)) := swap j j' * π
    have hinv : Function.Involutive f := fun π => by simp [f, ← mul_assoc]
    apply (involutive_bijOn hinv ?_ ?_).ncard_eq
    · intro π h
      exact ⟨slot_exchange_support h.1 hj hj' hGj hGj',
        by simp [f, mul_apply, show π i = j from h.2.1], slot_exchange_completion h.2.2 hHj hHj'⟩
    · intro π h
      exact ⟨slot_exchange_support h.1 hj hj' hGj hGj',
        by simp [f, mul_apply, show π i = j' from h.2.1], slot_exchange_completion h.2.2 hHj hHj'⟩
  · intro j _ _ _ i hi hGi hHi i' hi' hGi' hHi'
    apply hcompare
    let f (π : Perm (Fin n)) := π * swap i i'
    have hinv : Function.Involutive f := fun π => by simp [f, mul_assoc]
    apply (involutive_bijOn hinv ?_ ?_).ncard_eq
    · intro π h
      exact ⟨row_exchange_support h.1 hi hi' hGi hGi',
        by simp [f, mul_apply, show π i = j from h.2.1], row_exchange_completion h.2.2 hHi hHi'⟩
    · intro π h
      exact ⟨row_exchange_support h.1 hi hi' hGi hGi',
        by simp [f, mul_apply, show π i' = j from h.2.1], row_exchange_completion h.2.2 hHi hHi'⟩

theorem uniform_block_switch :
    SwitchBound (uniformOn (blockSupport G rows slots)) G rows slots 1 := by
  classical
  by_cases hS : (blockSupport G rows slots).Nonempty
  · letI := isProbabilityMeasure_uniformOn (blockSupport G rows slots).toFinite hS
    apply switch_of_atom_bounds zero_le_one (uniform_supported _) (l := 1 / (blockSupport G rows slots).ncard)
    intro π hπ
    have hinter : blockSupport G rows slots ∩ {π} = {π} := by
      ext x
      simp +contextual [hπ]
    simp [chance_uniform, hinter]
  · have he : blockSupport G rows slots = ∅ := Set.not_nonempty_iff_eq_empty.1 hS
    simp [he, SwitchBound, chance]

end LuceCycles.Tier2
