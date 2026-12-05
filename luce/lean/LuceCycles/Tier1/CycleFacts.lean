-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Limits
import LuceCycles.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

open MeasureTheory Equiv.Perm
open scoped BigOperators ENNReal

namespace LuceCycles.Tier1

instance {n : ℕ} {arr : Arrangement} {d : ℝ} : IsProbabilityMeasure (permLaw n arr d) where
  measure_univ := by
    have hnonneg (σ : Equiv.Perm (Fin n)) : 0 ≤ plMass (rate arr d) σ := by
      unfold plMass
      exact Finset.prod_nonneg fun _ _ =>
        div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    simp only [permLaw, Measure.finsetSum_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnonneg _)]
    change ENNReal.ofReal (∑ i, plMass (rate arr d) (i⁻¹)) = 1
    have hsum : ∑ i : Equiv.Perm (Fin n), plMass (rate arr d) i⁻¹ = ∑ i, plMass (rate arr d) i :=
      Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (plMass (rate arr d))
    rw [hsum]
    rw [Sanity.plMass_total (rate arr d) (fun _ => Real.exp_pos _), ENNReal.ofReal_one]

theorem chance_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) :
    0 ≤ chance μ E := ENNReal.toReal_nonneg

theorem chance_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E F : Set Ω} (h : E ⊆ F) : chance μ E ≤ chance μ F :=
  measureReal_mono h

theorem chance_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set Ω) : chance μ E ≤ 1 := by
  exact measureReal_le_one

theorem integral_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) :
    (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ) = chance μ E := by
  rw [integral_indicator hE]
  simp [chance]

theorem chance_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} {f : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hE : ∀ x ∈ E, t ≤ f x) :
    chance μ E ≤ (∫ x, f x ∂μ) / t := by
  apply (le_div_iff₀ ht).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (chance_mono μ hE) ht.le).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hf t)

theorem cycleLength_eq_support {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) (hs : s ∈ σ.support) :
    cycleLength σ s = (σ.cycleOf s).support.card := by
  unfold cycleLength
  congr 1
  ext x
  simp only [markedCycle, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_support_cycleOf_iff, hs, and_true]

theorem cycleLength_of_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) (hs : s ∉ σ.support) : cycleLength σ s = 1 := by
  have hs' := notMem_support.mp hs
  have h : markedCycle σ s = {s} := by
    ext x
    simp only [markedCycle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hs' i)
    · rintro rfl
      exact SameCycle.rfl
  simp [cycleLength, h]

theorem rankedLength_le_largest {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (j : ℕ) : rankedLength σ j ≤ largestCycle σ := by
  let l := (cycleLengths σ).sort (· ≥ ·)
  by_cases hj : j < l.length
  · have h0 : 0 < l.length := Nat.zero_lt_of_lt hj
    have hsort : l.SortedGE := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
    change l[j]?.getD 0 ≤ l[0]?.getD 0
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h0]
    exact hsort.getElem_ge_getElem_of_le (Nat.zero_le j)
  · change l[j]?.getD 0 ≤ _
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

theorem cycleLength_exists_rank {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) : ∃ j, rankedLength σ j = cycleLength σ s := by
  have h : cycleLength σ s ∈ cycleLengths σ := by
    by_cases hs : s ∈ σ.support
    · rw [cycleLength_eq_support σ s hs, cycleLengths, Multiset.mem_add]
      exact Or.inl (Multiset.mem_map.mpr ⟨σ.cycleOf s,
        cycleOf_mem_cycleFactorsFinset_iff.mpr hs, rfl⟩)
    · rw [cycleLength_of_fixed σ s hs, cycleLengths, Multiset.mem_add]
      have hc : 0 < (σ.supportᶜ : Finset α).card :=
        Finset.card_pos.mpr ⟨s, Finset.mem_compl.mpr hs⟩
      rw [Finset.card_compl] at hc
      exact Or.inr (Multiset.mem_replicate.mpr ⟨hc.ne', rfl⟩)
  have hmem := (Multiset.mem_sort (· ≥ ·)).2 h
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨j, by simpa [rankedLength, List.getElem?_eq_getElem hj] using heq⟩

theorem exists_cycleLength_eq_of_rank_pos {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {j : ℕ} (hj : 0 < rankedLength σ j) :
    ∃ s, cycleLength σ s = rankedLength σ j := by
  let l := (cycleLengths σ).sort (· ≥ ·)
  have hlt : j < l.length := by
    by_contra! h
    simp [rankedLength, ← show l = (cycleLengths σ).sort (· ≥ ·) from rfl,
      List.getElem?_eq_none h] at hj
  have hm : rankedLength σ j ∈ cycleLengths σ := by
    apply (Multiset.mem_sort (· ≥ ·)).1
    change l[j]?.getD 0 ∈ l
    simpa only [List.getElem?_eq_getElem hlt, Option.getD_some] using List.getElem_mem hlt
  rw [cycleLengths, Multiset.mem_add] at hm
  rcases hm with hm | hm
  · obtain ⟨c, hc, hcs⟩ := Multiset.mem_map.mp hm
    obtain ⟨s, hs⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hcyc := cycle_is_cycleOf hs hc
    have hs' : s ∈ σ.support := cycleOf_mem_cycleFactorsFinset_iff.mp (hcyc ▸ hc)
    exact ⟨s, by rw [cycleLength_eq_support σ s hs', ← hcyc]; exact hcs⟩
  · obtain ⟨hcard, heq⟩ := Multiset.mem_replicate.mp hm
    have hcomp : 0 < (σ.supportᶜ : Finset α).card := by rw [Finset.card_compl]; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcomp
    exact ⟨s, (cycleLength_of_fixed σ s (Finset.mem_compl.mp hs)).trans heq.symm⟩

theorem cycleLength_le_largest {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) : cycleLength σ s ≤ largestCycle σ := by
  obtain ⟨j, hj⟩ := cycleLength_exists_rank σ s
  rw [← hj]
  exact rankedLength_le_largest σ j

theorem largest_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : largestCycle σ ≤ Fintype.card α := by
  by_cases h : 0 < largestCycle σ
  · obtain ⟨s, hs⟩ := exists_cycleLength_eq_of_rank_pos σ h
    change cycleLength σ s = largestCycle σ at hs
    rw [← hs]
    exact Finset.card_le_univ _
  · simp [Nat.eq_zero_of_not_pos h]

theorem largest_le_sum_lengths {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : largestCycle σ ^ 2 ≤ ∑ s : α, cycleLength σ s := by
  classical
  by_cases h : 0 < largestCycle σ
  · obtain ⟨s, hs⟩ := exists_cycleLength_eq_of_rank_pos σ h
    change cycleLength σ s = largestCycle σ at hs
    calc
      largestCycle σ ^ 2 = ∑ x ∈ markedCycle σ s, cycleLength σ x := by
        rw [pow_two, ← hs]
        symm
        calc
          (∑ x ∈ markedCycle σ s, cycleLength σ x) =
              ∑ _x ∈ markedCycle σ s, cycleLength σ s := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxs : σ.SameCycle s x := (Finset.mem_filter.mp hx).2
            apply congrArg Finset.card
            ext y
            simp only [markedCycle, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hxs.trans, hxs.symm.trans⟩
          _ = _ := by simp [Finset.sum_const, cycleLength]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · simp [Nat.eq_zero_of_not_pos h]

theorem largest_le_long_labels {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {t : ℝ} (ht : 0 ≤ t) (h : t < (largestCycle σ : ℝ)) :
    t ≤ ((Finset.univ.filter fun s : α => t < (cycleLength σ s : ℝ)).card : ℝ) := by
  classical
  have hpos : 0 < largestCycle σ := by exact_mod_cast ht.trans_lt h
  obtain ⟨s, hs⟩ := exists_cycleLength_eq_of_rank_pos σ hpos
  have hsub : markedCycle σ s ⊆ Finset.univ.filter (fun x => t < (cycleLength σ x : ℝ)) := by
    intro x hx
    have hxs : σ.SameCycle s x := (Finset.mem_filter.mp hx).2
    have heq : markedCycle σ x = markedCycle σ s := by
      ext y
      simp only [markedCycle, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxs.trans, hxs.symm.trans⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change t < (cycleLength σ x : ℝ)
    have hl : cycleLength σ x = cycleLength σ s := congrArg Finset.card heq
    rw [hl, hs]
    exact h
  have hcard := Finset.card_le_card hsub
  change cycleLength σ s ≤ _ at hcard
  rw [hs] at hcard
  exact h.le.trans (by exact_mod_cast hcard)

end LuceCycles.Tier1
