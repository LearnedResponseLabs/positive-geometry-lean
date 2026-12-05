-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section04
import LuceCycles.Tier2.MatchingEvents

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LuceCycles.Tier2

variable {n : ℕ} {G : PartialGraph n} {held : Finset (Fin n)}

theorem held_slot_stays_free {j : Fin n} (hj : j ∈ held) (hfree : FreeSlot G j)
    (r : ℕ) (sample : Perm (Fin n) × Perm (Fin n)) :
    FreeSlot (holdbackHistory G held r sample) j := by
  classical
  intro i hi
  obtain h | ⟨_, hkeep, he⟩ := extendGraph_edge.1 hi
  · exact hfree i h
  · rw [he] at hkeep
    have hf := List.mem_filter.1 (List.mem_of_mem_take hkeep)
    exact (of_decide_eq_true hf.2).2 hj

theorem holdback_probability {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (holdbackLaw μ) := by
  unfold holdbackLaw uniformFinite
  infer_instance

theorem chance_holdback_fst {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    (E : Set (Perm (Fin n))) :
    chance (holdbackLaw μ) (E ×ˢ (univ : Set (Perm (Fin n)))) = chance μ E := by
  unfold holdbackLaw chance
  have hp : IsProbabilityMeasure (uniformFinite (Perm (Fin n))) := by
    unfold uniformFinite
    infer_instance
  simp [Measure.real, Measure.prod_prod]

theorem holdback_positive_path_chance_of_marginal {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {ν : Measure (Perm (Fin n) × Perm (Fin n))} [IsProbabilityMeasure ν]
    (hMarginal : ν.map Prod.fst = μ) {K : ℝ} (hK : 0 ≤ K) (hS : SupportedBy μ (completions G))
    (hSw : SwitchBound μ G (freeRows G) (freeSlots G) K)
    (hheld : held.Nonempty) (hfree : ∀ j ∈ held, FreeSlot G j)
    {a b : Fin n} (hb : FreeSlot G b)
    (E : Set (Perm (Fin n) × Perm (Fin n)))
    (hpath : ∀ sample, sample.1 ∈ completions G → sample ∈ E →
      ∃ r j, (holdbackHistory G held r sample).edge a = some j ∧
        Reaches (holdbackHistory G held r sample) j b) :
    chance ν E ≤ K / held.card := by
  classical
  let F := finishBlock G (freeRows G) (freeSlots G)
  let A := firstHitEvent F (insert b held) {b} a
  have hmeasure (S : Set (Perm (Fin n))) :
      ν (Prod.fst ⁻¹' S) = μ S := by
    rw [← hMarginal, Measure.map_apply measurable_fst (MeasurableSet.of_discrete)]
  have hpre (S : Set (Perm (Fin n))) :
      Prod.fst ⁻¹' S = S ×ˢ (univ : Set (Perm (Fin n))) := by
    ext x
    simp
  have hsupport : SupportedBy ν (completions G ×ˢ univ) := by
    rw [SupportedBy, ae_iff]
    change ν ((completions G ×ˢ (univ : Set (Perm (Fin n))))ᶜ) = 0
    rw [← hpre, ← Set.preimage_compl]
    exact (hmeasure _).trans (ae_iff.1 hS)
  refine (chance_le_on_support hsupport (F := A ×ˢ univ) ?_).trans ?_
  · rintro sample ⟨hE, hπ, _⟩
    obtain ⟨r, j, hj, hjb⟩ := hpath sample hπ hE
    have hhist : sample.1 ∈ completions (holdbackHistory G held r sample) :=
      extendGraph_completion hπ _
    obtain ⟨l, hl⟩ := positive_path_hits ⟨j, hj, hjb⟩ (B := held)
      (fun i j hj hij _ => (held_slot_stays_free hj (hfree j hj) r sample i hij).elim)
    exact ⟨⟨l, hitsWithin_mono_graph (extends_fullBlock hπ hhist) hl⟩, Set.mem_univ _⟩
  · have hchance : chance ν (A ×ˢ univ) = chance μ A := by
      rw [← hpre]
      simp only [chance, Measure.real, hmeasure]
    rw [hchance]
    have hSb : SupportedBy μ (blockSupport G (freeRows G) (freeSlots G)) := by
      rwa [blockSupport_all_free]
    apply firstHit_bound hK (fun _ => mem_freeRows.1) (fun _ => mem_freeSlots.1) hSb hSw hheld
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mem_freeSlots.2 hb
    · exact mem_freeSlots.2 (hfree j hj)

theorem holdback_positive_path_chance {μ : Measure (Perm (Fin n))} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (hS : SupportedBy μ (completions G))
    (hSw : SwitchBound μ G (freeRows G) (freeSlots G) K)
    (hheld : held.Nonempty) (hfree : ∀ j ∈ held, FreeSlot G j)
    {a b : Fin n} (hb : FreeSlot G b)
    (E : Set (Perm (Fin n) × Perm (Fin n)))
    (hpath : ∀ sample, sample.1 ∈ completions G → sample ∈ E →
      ∃ r j, (holdbackHistory G held r sample).edge a = some j ∧
        Reaches (holdbackHistory G held r sample) j b) :
    chance (holdbackLaw μ) E ≤ K / held.card := by
  letI : IsProbabilityMeasure (holdbackLaw μ) := holdback_probability
  have hMarginal : (holdbackLaw μ).map Prod.fst = μ := by
    rw [holdbackLaw]
    unfold uniformFinite
    exact measurePreserving_fst.map_eq
  exact holdback_positive_path_chance_of_marginal hMarginal hK hS hSw hheld hfree hb E hpath

theorem holding_back : LuceCycles.Statements.lem_holdback := by
  classical
  intro n m k G held μ K hμ hk _ hcard _ hfree hS hSw ν hOrder atStep
  letI := hμ
  letI : IsProbabilityMeasure ν := hOrder.1
  have hSw' : SwitchBound μ G (freeRows G) (freeSlots G) K := by
    simpa [freeRows, freeSlots] using hSw
  have hheld : held.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨π₀, hπ₀⟩ := support_nonempty hS
  have hSb : SupportedBy μ (blockSupport G (freeRows G) (freeSlots G)) := by
    rwa [blockSupport_all_free]
  have hr : (freeRows G).Nonempty := by
    obtain ⟨j, hj⟩ := hheld
    have hj' : j ∈ freeSlots G := mem_freeSlots.2 (hfree _ hj)
    have hπb : π₀ ∈ blockSupport G (freeRows G) (freeSlots G) := by rwa [blockSupport_all_free]
    change j ∈ (freeSlots G : Set (Fin n)) at hj'
    rw [← hπb.2] at hj'
    obtain ⟨i, hi, _⟩ := hj'
    exact ⟨i, hi⟩
  have hK := switch_nonneg_of_row hr (fun _ => mem_freeRows.1) (fun _ => mem_freeSlots.1) hSb hSw'
  constructor
  · intro s hs
    obtain ⟨a, has, ha⟩ := exists_tail hπ₀ hs
    refine (holdback_positive_path_chance_of_marginal hOrder.2 hK hS hSw' hheld hfree (a := a) ha _ ?_).trans
      (by rw [hcard])
    rintro sample hπ ⟨r, _, hr⟩
    obtain ⟨j, hj, hja⟩ := positive_path_to_own_tail (extendGraph_extends _)
      (extendGraph_completion hπ _) has hr
    exact ⟨r, j, hj, hja⟩
  · intro s t hs ht hd
    obtain ⟨a, has, ha⟩ := exists_tail hπ₀ hs
    obtain ⟨b, hbt, hb⟩ := exists_tail hπ₀ ht
    let A : Set (Perm (Fin n) × Perm (Fin n)) := {sample | ∃ r ≤ m - k, Reaches (atStep r sample) s t}
    let B : Set (Perm (Fin n) × Perm (Fin n)) := {sample | ∃ r ≤ m - k, Reaches (atStep r sample) t s}
    have hA : chance ν A ≤ K / (held.card : ℝ) := by
      apply holdback_positive_path_chance_of_marginal hOrder.2 hK hS hSw' hheld hfree (a := a) hb
      rintro sample hπ ⟨r, _, hr⟩
      obtain ⟨j, hj, hjb⟩ := positive_path_to_tail (extendGraph_extends _)
        (extendGraph_completion hπ _) has hbt hd hr
      exact ⟨r, j, hj, hjb⟩
    have hB : chance ν B ≤ K / (held.card : ℝ) := by
      apply holdback_positive_path_chance_of_marginal hOrder.2 hK hS hSw' hheld hfree (a := b) ha
      rintro sample hπ ⟨r, _, hr⟩
      obtain ⟨j, hj, hja⟩ := positive_path_to_tail (extendGraph_extends _)
        (extendGraph_completion hπ _) hbt has (fun h => hd (h.elim Or.inr Or.inl)) hr
      exact ⟨r, j, hj, hja⟩
    have hsub : {sample | ∃ r ≤ m - k, SameComponent (atStep r sample) s t} ⊆ A ∪ B := by
      rintro sample ⟨r, hr, h | h⟩
      · exact Or.inl ⟨r, hr, h⟩
      · exact Or.inr ⟨r, hr, h⟩
    rw [mul_div_assoc, two_mul]
    exact ((measureReal_mono hsub).trans (measureReal_union_le A B)).trans
      (by simpa only [chance, hcard] using add_le_add hA hB)

end LuceCycles.Tier2
