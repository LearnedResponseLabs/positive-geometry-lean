-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section04
import LuceCycles.Tier2.MatchingEvents

open Equiv Equiv.Perm MeasureTheory Set Relation

namespace LuceCycles.Tier2

variable {n : ℕ} {G : PartialGraph n} {rows slots : Finset (Fin n)}

theorem mem_externalSlots {j : Fin n} :
    j ∈ externalSlots G rows slots ↔ j ∈ slots ∧ FreeSlot G j ∧ ¬ ∃ i ∈ rows, Reaches G j i := by
  classical
  simp [externalSlots]

theorem external_reaches_freeSlot {π : Perm (Fin n)} (hπ : π ∈ completions G)
    {j b : Fin n} (hj : j ∈ externalSlots G rows slots) (hb : FreeSlot G b)
    (hjb : Reaches (finishBlock G rows slots π) j b) : j = b := by
  obtain ⟨_, hjf, hjext⟩ := mem_externalSlots.1 hj
  obtain ⟨head, hreach, hfree⟩ := exists_head hπ (open_of_freeSlot hjf)
  have hnot : head ∉ rows := fun h => hjext ⟨head, h, hreach⟩
  have hf : FreeLabel (finishBlock G rows slots π) head := block_edge_eq_none hfree hnot
  exact freeSlot_reaches_eq hb (reaches_of_terminal_path (extendGraph_extends _) hreach hf hjb)

theorem block_freeSlot_outside {π : Perm (Fin n)} {b : Fin n}
    (hb : FreeSlot G b) (hnot : b ∉ slots) : FreeSlot (finishBlock G rows slots π) b := by
  intro i hi
  rcases extendGraph_edge.1 hi with h | ⟨_, ⟨_, hs⟩, h⟩
  · exact hb i h
  · exact hnot (h ▸ hs)

theorem no_positive_path_to_freeSlot {P : PartialGraph n} {a b : Fin n} (hb : FreeSlot P b) :
    ¬ (∃ j, P.edge a = some j ∧ Reaches P j b) := by
  rintro ⟨j, hj, hjb⟩
  rcases hjb.cases_tail with he | ⟨i, _, hi⟩
  · subst j
    exact hb a hj
  · exact hb i hi

theorem block_positive_path_chance {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (hrows : ∀ i ∈ rows, FreeLabel G i) (hslots : ∀ j ∈ slots, FreeSlot G j)
    (hS : SupportedBy μ (blockSupport G rows slots)) (hSw : SwitchBound μ G rows slots K)
    (hExt : (externalSlots G rows slots).Nonempty) {a b : Fin n} (hb : FreeSlot G b)
    (E : Set (Perm (Fin n))) (hpath : ∀ π ∈ blockSupport G rows slots, π ∈ E →
      ∃ j, (finishBlock G rows slots π).edge a = some j ∧ Reaches (finishBlock G rows slots π) j b) :
    chance μ E ≤ K / (externalSlots G rows slots).card := by
  classical
  let B := externalSlots G rows slots
  by_cases hbs : b ∈ slots
  · refine (chance_le_on_support hS (F := firstHitEvent (finishBlock G rows slots) (insert b B) {b} a) ?_).trans ?_
    · intro π hπ
      exact positive_path_hits (hpath π hπ.2 hπ.1) (fun _ j hj _ h =>
        external_reaches_freeSlot hπ.2.1 hj hb h)
    · apply firstHit_bound hK hrows hslots hS hSw hExt
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hbs
      · exact (mem_externalSlots.1 hj).1
  · rw [chance_eq_on_support hS (F := ∅) (fun π hp => ⟨fun h =>
      (no_positive_path_to_freeSlot (block_freeSlot_outside hb hbs) (hpath π hp h)).elim,
      fun h => h.elim⟩)]
    simpa [chance] using div_nonneg hK (Nat.cast_nonneg B.card)

theorem completing_block : LuceCycles.Statements.lem_block := by
  classical
  intro n b G rows slots μ K hμ hb hcard hrows hslots hS hSw finish
  letI := hμ
  let B := externalSlots G rows slots
  have hB : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le ((lt_of_lt_of_le Nat.zero_lt_one hb)) hcard)
  have hr : rows.Nonempty := by
    obtain ⟨π, hπ⟩ := support_nonempty hS
    obtain ⟨j, hj⟩ := hB
    have hjs : j ∈ slots := (mem_externalSlots.1 hj).1
    have hjim : j ∈ π '' (rows : Set (Fin n)) := by rwa [hπ.2]
    obtain ⟨i, hi, _⟩ := hjim
    exact ⟨i, hi⟩
  have hK := switch_nonneg_of_row hr hrows hslots hS hSw
  have hbound : K / (B.card : ℝ) ≤ K / b :=
    div_le_div_of_nonneg_left hK (by exact_mod_cast hb) (by exact_mod_cast hcard)
  obtain ⟨π₀, hπ₀⟩ := support_nonempty hS
  constructor
  · intro s hs
    obtain ⟨a, has, ha⟩ := exists_tail hπ₀.1 hs
    refine (block_positive_path_chance hK hrows hslots hS hSw hB (a := a) ha _ ?_).trans hbound
    intro π hπ h
    exact positive_path_to_own_tail (extendGraph_extends _) (extendGraph_completion hπ.1 _) has h
  · intro s t hs ht hd
    obtain ⟨a, has, ha⟩ := exists_tail hπ₀.1 hs
    obtain ⟨c, hct, hc⟩ := exists_tail hπ₀.1 ht
    have hforward : chance μ {π | Reaches (finish π) s t} ≤ K / b := by
      refine (block_positive_path_chance hK hrows hslots hS hSw hB (a := a) hc _ ?_).trans hbound
      intro π hπ h
      exact positive_path_to_tail (extendGraph_extends _) (extendGraph_completion hπ.1 _) has hct hd h
    have hback : chance μ {π | Reaches (finish π) t s} ≤ K / b := by
      refine (block_positive_path_chance hK hrows hslots hS hSw hB (a := c) ha _ ?_).trans hbound
      intro π hπ h
      exact positive_path_to_tail (extendGraph_extends _) (extendGraph_completion hπ.1 _) hct has
        (fun h' => hd (h'.elim Or.inr Or.inl)) h
    change chance μ ({π | Reaches (finish π) s t} ∪ {π | Reaches (finish π) t s}) ≤ _
    rw [mul_div_assoc, two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hforward hback)

end LuceCycles.Tier2
