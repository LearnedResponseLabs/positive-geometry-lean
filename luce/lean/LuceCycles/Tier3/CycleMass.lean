-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Elementary

open Equiv Equiv.Perm
open scoped BigOperators

namespace LuceCycles.Tier3

/-- A cycle contributes its length times the weight of any one of its marks. -/
theorem cycle_weight_sum {n : ℕ} (σ : Perm (Fin n)) (f : ℕ → ℝ) :
    (∑ s : Fin n, f (cycleLength σ s)) =
      ((cycleLengths σ).map fun j : ℕ => (j : ℝ) * f j).sum := by
  classical
  have hfib (c : Perm (Fin n)) (hc : c ∈ σ.cycleFactorsFinset) :
      σ.support.filter (fun s => σ.cycleOf s = c) = c.support := by
    ext s
    simp only [Finset.mem_filter]
    refine ⟨?_, fun hs => ⟨mem_cycleFactorsFinset_support_le hc hs, (cycle_is_cycleOf hs hc).symm⟩⟩
    rintro ⟨hs, rfl⟩
    exact mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl, hs⟩
  have hMap : ∀ s ∈ σ.support, σ.cycleOf s ∈ σ.cycleFactorsFinset :=
    fun s hs => cycleOf_mem_cycleFactorsFinset_iff.mpr hs
  have hSupport :
      (∑ s ∈ σ.support, f (cycleLength σ s)) =
        ∑ c ∈ σ.cycleFactorsFinset, (c.support.card : ℝ) * f c.support.card := by
    rw [← Finset.sum_fiberwise_of_maps_to hMap]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hfib c hc]
    calc
      _ = ∑ _s ∈ c.support, f c.support.card := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Tier1.cycleLength_eq_support σ s (mem_cycleFactorsFinset_support_le hc hs),
          ← cycle_is_cycleOf hs hc]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hFixed :
      (∑ s ∈ σ.supportᶜ, f (cycleLength σ s)) =
        (n - σ.support.card : ℕ) • f 1 := by
    calc
      _ = ∑ _s ∈ σ.supportᶜ, f 1 := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [Tier1.cycleLength_of_fixed σ s (Finset.mem_compl.mp hs)]
      _ = _ := by simp only [Finset.sum_const, Finset.card_compl, Fintype.card_fin]
  rw [← Finset.sum_add_sum_compl σ.support, hSupport, hFixed]
  simp only [cycleLengths, cycleType, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate, Nat.cast_one, one_mul,
    Fintype.card_fin, Function.comp_apply]
  rfl

theorem rankedLength_zero_of_long {n : ℕ} (σ : Perm (Fin n)) {j : ℕ}
    (hj : (cycleLengths σ).card ≤ j) : rankedLength σ j = 0 := by
  unfold rankedLength
  rw [List.getElem?_eq_none (by simpa using hj)]
  rfl

theorem rankedLength_antitone {n : ℕ} (σ : Perm (Fin n)) : Antitone (rankedLength σ) := by
  intro i j hij
  let L := (cycleLengths σ).sort (· ≥ ·)
  by_cases h : j < L.length
  · have hi := lt_of_le_of_lt hij h
    have hsort : L.SortedGE := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
    change L[j]?.getD 0 ≤ L[i]?.getD 0
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hi]
    exact hsort.getElem_ge_getElem_of_le hij
  · rw [rankedLength_zero_of_long σ (by simpa [L] using le_of_not_gt h)]
    exact Nat.zero_le _

theorem ranked_weight_sum {n : ℕ} (σ : Perm (Fin n)) (f : ℕ → ℝ) :
    (∑' j, (rankedLength σ j : ℝ) * f (rankedLength σ j)) =
      ∑ s : Fin n, f (cycleLength σ s) := by
  let L := (cycleLengths σ).sort (· ≥ ·)
  let g (k : ℕ) := (k : ℝ) * f k
  change (∑' j, g (rankedLength σ j)) = _
  have hz (j : ℕ) (hj : j ∉ Finset.range L.length) : g (rankedLength σ j) = 0 := by
    rw [rankedLength_zero_of_long σ (by simpa [L] using hj)]
    simp [g]
  rw [tsum_eq_sum hz, ← Fin.sum_univ_eq_sum_range, cycle_weight_sum]
  have hg (j : Fin L.length) : rankedLength σ j.val = L[j] := by
    change L[j.val]?.getD 0 = L[j]
    rw [List.getElem?_eq_getElem j.isLt]
    rfl
  simp_rw [hg]
  rw [← List.sum_ofFn]
  calc
    _ = (L.map g).sum := congrArg List.sum (List.ofFn_getElem_eq_map L g)
    _ = _ := by
      change (L.map g : Multiset ℝ).sum = _
      rw [← Multiset.map_coe, Multiset.sort_eq]

theorem normalized_sum {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    ∑' j, normalizedCycles σ j = 1 := by
  have h := ranked_weight_sum σ (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [show (∑' j, normalizedCycles σ j) = (∑' j, (rankedLength σ j : ℝ)) / n from
    tsum_div_const]
  rw [h, div_self (by exact_mod_cast hn.ne')]

/-- The sum of squares is the sum of the marked cycle lengths, normalized by the squared size. -/
theorem cycleSquareSum_eq {n : ℕ} (σ : Perm (Fin n)) :
    cycleSquareSum σ = (∑ s : Fin n, (cycleLength σ s : ℝ)) / (n : ℝ) ^ 2 := by
  simp only [cycleSquareSum, normalizedCycles, div_pow]
  rw [tsum_div_const]
  simp only [pow_two]
  rw [ranked_weight_sum σ (fun j => (j : ℝ))]

/-- Equation (sum-squares), stated as a sum over pairs of labels. -/
theorem cycleSquareSum_pairs {n : ℕ} (σ : Perm (Fin n)) :
    cycleSquareSum σ =
      (∑ s : Fin n, ∑ t : Fin n, if σ.SameCycle s t then (1 : ℝ) else 0) / (n : ℝ) ^ 2 := by
  rw [cycleSquareSum_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [cycleLength, markedCycle, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  push_cast
  rfl

theorem shortCycleMass_eq_ranks {n : ℕ} (σ : Perm (Fin n)) (ε : ℝ) :
    shortCycleMass ε σ =
      ∑' j, if (rankedLength σ j : ℝ) ≤ ε * n then normalizedCycles σ j else 0 := by
  let f (k : ℕ) : ℝ := if (k : ℝ) ≤ ε * n then 1 else 0
  have h := ranked_weight_sum σ f
  have hσ : (∑ s : Fin n, f (cycleLength σ s)) =
      ((Finset.univ.filter fun s : Fin n => (cycleLength σ s : ℝ) ≤ ε * n).card : ℝ) := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, f]
    push_cast
    rfl
  rw [hσ] at h
  unfold shortCycleMass
  rw [← h, ← tsum_div_const]
  apply tsum_congr
  intro j
  dsimp [f]
  split_ifs <;> simp [normalizedCycles]

end LuceCycles.Tier3
