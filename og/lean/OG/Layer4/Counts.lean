/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import Mathlib.Tactic

open BigOperators
namespace OG.L4

lemma record_card_sum {N : ℕ} (gs : List (Fin (2*N))) (J : Finset (Fin (2*N))) :
    ((record gs J).card : ℤ) = ∑ m ∈ Finset.range gs.length, if recordAt gs J m then (1 : ℤ) else 0 := by
  simp [record, Finset.sum_boole]

lemma spike_count_sum {N : ℕ} (gs : List (Fin (2*N))) :
    (spikeCount gs : ℤ) = ∑ m ∈ Finset.range gs.length,
      if ((gs[m]?).map fun g => (g.val % 2 = 0 : Bool)) = some true then (1 : ℤ) else 0 := by
  induction gs with
  | nil => simp [spikeCount]
  | cons g gs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some]
    rw [← ih]
    simp only [spikeCount, List.filter_cons]
    split_ifs <;> simp_all

lemma record_count_candidate {N : ℕ} (gs : List (Fin (2*N))) (J : Finset (Fin (2*N))) :
    ((record gs J).card : ℤ) - spikeCount gs = cValue gs J := by
  rw [record_card_sum, spike_count_sum, ← Finset.sum_sub_distrib]
  unfold cValue
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m < gs.length := Finset.mem_range.mp hm
  rw [List.getElem?_eq_getElem hm']
  simp only [recordAt, splitWeight, List.getElem?_eq_getElem hm', Option.map_some]
  have hg : (gs[m]).val % 2 = 0 ∨ (gs[m]).val % 2 = 1 := by omega
  rcases hg with hg | hg <;> by_cases hs : Splits (trajAt gs J (m+1)) gs[m] <;>
    simp [hg, hs]

end OG.L4
