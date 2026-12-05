-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.FirstHit

open Equiv Equiv.Perm MeasureTheory Set
open scoped BigOperators

namespace LuceCycles.Tier2

variable {n : ℕ}

def emptyGraph (n : ℕ) : PartialGraph n := ⟨fun _ => none⟩

@[simp] theorem completions_emptyGraph : completions (emptyGraph n) = univ := by
  ext π
  simp [completions, emptyGraph]

def addEdge (H : PartialGraph n) (i j : Fin n) : PartialGraph n :=
  ⟨Function.update H.edge i (some j)⟩

theorem completions_addEdge {H : PartialGraph n} {i j : Fin n} (hi : FreeLabel H i) :
    completions (addEdge H i j) = completions H ∩ {π | π i = j} := by
  ext π
  constructor
  · intro h
    refine ⟨?_, h i j (by simp [addEdge])⟩
    intro a b hab
    have hai : a ≠ i := by
      rintro rfl
      rw [hi] at hab
      cases hab
    exact h a b (by simpa [addEdge, Function.update_of_ne hai] using hab)
  · rintro ⟨hH, hij⟩ a b hab
    by_cases hai : a = i
    · subst a
      have hb : j = b := by simpa [addEdge] using hab
      exact hij.trans hb
    · exact hH a b (by simpa [addEdge, Function.update_of_ne hai] using hab)

theorem addEdge_freeSlot {H : PartialGraph n} {i j x : Fin n}
    (hx : FreeSlot H x) (hjx : j ≠ x) : FreeSlot (addEdge H i j) x := by
  intro a ha
  by_cases hai : a = i
  · subst a
    exact hjx (by simpa [addEdge] using ha)
  · exact hx a (by simpa [addEdge, Function.update_of_ne hai] using ha)

/-- Partial query answers involving only rows and slots of the designated block. -/
def InsideBlock (H : PartialGraph n) (rows slots : Finset (Fin n)) : Prop :=
  ∀ i j, H.edge i = some j → i ∈ rows ∧ j ∈ slots

theorem addEdge_insideBlock {H : PartialGraph n} {rows slots : Finset (Fin n)} {i j : Fin n}
    (hH : InsideBlock H rows slots) (hi : i ∈ rows) (hj : j ∈ slots) :
    InsideBlock (addEdge H i j) rows slots := by
  intro a b h
  by_cases hai : a = i
  · subst a
    have : j = b := by simpa [addEdge] using h
    subst b
    exact ⟨hi, hj⟩
  · exact hH a b (by simpa [addEdge, Function.update_of_ne hai] using h)

def blockSupport (G : PartialGraph n) (rows slots : Finset (Fin n)) :
    Set (Perm (Fin n)) :=
  {π ∈ completions G | π '' (rows : Set (Fin n)) = slots}

noncomputable def finishBlock (G : PartialGraph n) (rows slots : Finset (Fin n))
    (π : Perm (Fin n)) : PartialGraph n :=
  extendGraph G π (fun i j => i ∈ rows ∧ j ∈ slots)

theorem block_image {G : PartialGraph n} {rows slots : Finset (Fin n)} {π : Perm (Fin n)}
    (hπ : π ∈ blockSupport G rows slots) {i : Fin n} (hi : i ∈ rows) :
    π i ∈ slots := by
  have : π i ∈ π '' (rows : Set (Fin n)) := ⟨i, hi, rfl⟩
  rwa [hπ.2] at this

theorem block_edge {G : PartialGraph n} {rows slots : Finset (Fin n)} {π : Perm (Fin n)}
    (hπ : π ∈ blockSupport G rows slots) {i : Fin n} (hi : i ∈ rows) :
    (finishBlock G rows slots π).edge i = some (π i) := by
  cases h : G.edge i with
  | none => exact extendGraph_edge.2 (Or.inr ⟨h, ⟨hi, block_image hπ hi⟩, rfl⟩)
  | some j => exact extendGraph_edge.2 (Or.inl (by rwa [hπ.1 i j h] ))

theorem block_edge_eq_none {G : PartialGraph n} {rows slots : Finset (Fin n)} {π : Perm (Fin n)}
    {i : Fin n} (hi : FreeLabel G i) (hout : i ∉ rows) :
    (finishBlock G rows slots π).edge i = none := by
  change G.edge i = none at hi
  simp [finishBlock, extendGraph, revealEdges, hi, hout]

section Partitions

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
variable {μ : Measure α} [IsFiniteMeasure μ]

theorem chance_partition {S E : Set α} (hS : SupportedBy μ S)
    (U : Finset β) (piece : β → Set α)
    (hd : Set.PairwiseDisjoint (U : Set β) piece)
    (hE : ∀ x ∈ S, x ∈ E ↔ ∃ j ∈ U, x ∈ piece j) :
    chance μ E = ∑ j ∈ U, chance μ (piece j) := by
  unfold chance
  rw [← measureReal_biUnion_finset hd (fun j _ => (piece j).toFinite.measurableSet)]
  exact chance_eq_on_support hS (fun x hx => (hE x hx).trans (by simp))

omit [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α] in
theorem fiber_disjoint (f : α → β) (E : β → Set α) (U : Finset β) :
    Set.PairwiseDisjoint (U : Set β) (fun j => E j ∩ {x | f x = j}) := by
  intro i _ j _ hij
  exact Set.disjoint_left.2 fun x hx hy => hij (hx.2.symm.trans hy.2)

end Partitions

theorem switch_slots_mass {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {G H : PartialGraph n} {rows slots : Finset (Fin n)} {K : ℝ}
    (hSw : SwitchBound μ G rows slots K) (hH : InsideBlock H rows slots)
    {i a b : Fin n} (hi : i ∈ rows) (hGi : FreeLabel G i) (hHi : FreeLabel H i)
    (ha : a ∈ slots) (hGa : FreeSlot G a) (hHa : FreeSlot H a)
    (hb : b ∈ slots) (hGb : FreeSlot G b) (hHb : FreeSlot H b) :
    chance μ (completions H ∩ {π | π i = a}) ≤
      K * chance μ (completions H ∩ {π | π i = b}) := by
  by_cases hpos : 0 < chance μ (completions H)
  · have h := ((hSw H hH hpos).1 i hi hGi hHi a ha hGa hHa b hb hGb hHb).1
    simpa only [given, inter_comm (a := {π : Perm (Fin n) | π i = a}),
      inter_comm (a := {π : Perm (Fin n) | π i = b}), ← mul_div_assoc,
      div_le_div_iff_of_pos_right hpos] using h
  · have hz : chance μ (completions H) = 0 := le_antisymm (le_of_not_gt hpos) measureReal_nonneg
    unfold chance at hz ⊢
    rw [measureReal_mono_null Set.inter_subset_left hz,
      measureReal_mono_null Set.inter_subset_left hz, mul_zero]

end LuceCycles.Tier2
