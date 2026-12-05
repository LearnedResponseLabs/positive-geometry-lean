-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.ExceptionalEvents.WindowGeometry
import Mathlib.Order.Interval.Finset.Nat

namespace LuceCycles.TwoPaths

private theorem first_secondary_or_empty {n : ℕ} (qs : List (WindowQuery n)) :
    (qs.filter fun q => q.2.isSome) = [] ∨
      ∃ t : Fin qs.length, (qs.get t).2.isSome ∧
        ∀ q ∈ qs.take t.val, q.2 = none := by
  cases h : qs.find? (fun q => q.2.isSome) with
  | none =>
    left
    apply List.filter_eq_nil_iff.mpr
    exact List.find?_eq_none.mp h
  | some q =>
    right
    obtain ⟨hs, t, ht, he, hpre⟩ := List.find?_eq_some_iff_getElem.mp h
    refine ⟨⟨t, ht⟩, ?_, ?_⟩
    · simpa only [List.get_eq_getElem, he] using hs
    · intro q' hq'
      obtain ⟨u, hu, rfl⟩ := List.mem_take_iff_getElem.mp hq'
      have hu' : u < t := hu.trans_le (Nat.min_le_left _ _)
      cases hq : (qs[u]).2 with
      | none => rfl
      | some i => simpa [hq] using hpre u hu'

private theorem freeSlot_fold_primary {n : ℕ} (σ : Equiv.Perm (Fin n))
    (qs : List (WindowQuery n)) (G : PartialGraph n) (r : Fin n)
    (hG : FreeSlot G r) (hq : ∀ q ∈ qs, q.2 = none ∧ q.1 ≠ r) :
    FreeSlot (qs.foldl (revealWindowQuery σ) G) r := by
  induction qs generalizing G with
  | nil => exact hG
  | cons q qs ih =>
    obtain ⟨hnone, hr⟩ := hq q (by simp)
    rw [List.foldl_cons]
    apply ih
    · intro u hu
      unfold revealWindowQuery at hu
      rw [hnone] at hu
      rcases Tier2.extendGraph_edge.mp hu with he | ⟨_, he, hσ⟩
      · exact hG u he
      · exact hr (he.symm.trans hσ)
    · intro q' hq'
      exact hq q' (List.mem_cons_of_mem _ hq')

private theorem scheduled_rank_free_before_first_secondary
    {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ : Equiv.Perm (Fin n)} (hW : WindowRange W s₁)
    (hσ : σ ∈ fibre W) (hR : 0 < W.R) {q : WindowQuery n} {i : Fin n}
    (hq : q ∈ windowQueries W) (hi : q.2 = some i)
    (t : ℕ) (hpre : ∀ q' ∈ (windowQueries W).take t, q'.2 = none) :
    windowPart W.arr (σ i) = 1 ∧ FreeSlot (windowState W σ t) (σ i) := by
  obtain ⟨ha, hrow, hb⟩ := window_secondary_data hq hi
  have hpart : windowPart W.arr (σ i) = 1 := by
    change allottedPart (windowPart W.arr) σ i = 1
    rw [congrFun hσ.2.2 i, hrow]
  refine ⟨hpart, freeSlot_fold_primary σ _ _ _ ?_ ?_⟩
  · intro u he
    obtain ⟨heq, hkeep⟩ := cut_edge_iff.mp he
    have hui := σ.injective heq
    subst u
    rcases hkeep with ⟨hp, _⟩ | ⟨_, _, hd⟩
    · omega
    · have hj := (window_query_rank_bounds hq).1
      have hjn := window_index_le_size q.1
      omega
  · intro q' hq'
    refine ⟨hpre q' hq', ?_⟩
    have hr := window_query_supply_range hW (List.mem_of_mem_take hq')
    have hprimary : windowPart W.arr q'.1 = 0 := by
      rw [ha]
      apply (fastLast_part_primary _).mpr
      simp [SupplyRange, ha] at hr
      omega
    intro he
    rw [he, hpart] at hprimary
    omega

/-- Lemma 10.6, Step 2. Count the secondary ranks used in the window by
their availability at the first secondary query and by their rank indices. -/
theorem secondary_schedule_pass : ScheduleGuardOfSupply := by
  classical
  intro n W s₁ σ hR hw hW hσ hcount
  by_cases ha : W.arr = .fastFirst
  · exact Or.inl ha
  right
  let qs := windowQueries W
  let secondary := qs.filter (fun q => q.2.isSome)
  let H := W.N + 2 * W.R
  rcases first_secondary_or_empty qs with hempty | ⟨t, ht, hpre⟩
  · change secondary.length ≤ ⌈(H : ℝ) + 2 * W.w⌉₊
    simp [secondary, hempty]
  let p := n + 1 - index (qs.get t).1
  let C := candidates W (windowState W σ t.val) (qs.get t)
  have hC : (C.ncard : ℝ) ≤ (21 / 20 : ℝ) * W.w := (hcount t ht).2
  have hCandidate : C = eligibleRanks (windowPart W.arr) (windowState W σ t.val) 1 p := by
    unfold C candidates
    cases h : (qs.get t).2 with
    | none =>
      change (qs.get t).2.isSome = true at ht
      rw [h] at ht
      cases ht
    | some i => rfl
  let extra : Set (Fin n) := {r | p < index r ∧ index r ≤ p + H}
  have hextra : extra.ncard ≤ H := by
    have hle := Set.ncard_le_ncard_of_injOn
      (s := extra) (t := (Finset.Ioc p (p + H) : Set ℕ)) index
      (fun r hr => Finset.mem_Ioc.mpr hr) window_index_injective.injOn
    rw [Set.ncard_coe_finset, Nat.card_Ioc, Nat.add_sub_cancel_left] at hle
    exact hle
  let row := fun q : WindowQuery n => q.2.getD q.1
  let S : Set (WindowQuery n) := (secondary.toFinset : Finset (WindowQuery n))
  have hmem {q : WindowQuery n} (hq : q ∈ S) : q ∈ qs ∧ q.2 = some (row q) := by
    have hm := List.mem_filter.mp (List.mem_toFinset.mp hq)
    refine ⟨hm.1, ?_⟩
    cases he : q.2 <;> simp_all [row]
  have hmap : ∀ q ∈ S, σ (row q) ∈ C ∪ extra := by
    intro q hq
    obtain ⟨hq, hi⟩ := hmem hq
    obtain ⟨hp, hf⟩ := scheduled_rank_free_before_first_secondary hW hσ hR hq hi t.val hpre
    obtain ⟨_, _, hb⟩ := window_secondary_data hq hi
    have hd : index (σ (row q)) ≤ W.b (row q) := hσ.2.1 _
    by_cases he : index (σ (row q)) ≤ p
    · exact Or.inl (hCandidate.symm ▸ ⟨hp, hf, he⟩)
    · right
      have hj := window_query_rank_bounds hq
      have hj₀ := window_query_rank_bounds (List.get_mem qs t)
      have hqsize := window_index_le_size q.1
      have htSize := window_index_le_size (qs.get t).1
      change p < index (σ (row q)) ∧ index (σ (row q)) ≤ p + H
      dsimp only [H, p]
      omega
  have hinj : Set.InjOn (fun q : WindowQuery n => σ (row q)) S := by
    intro q hq q' hq' he
    obtain ⟨hq, hi⟩ := hmem hq
    obtain ⟨hq', hi'⟩ := hmem hq'
    have hrow := σ.injective he
    have hb := (window_secondary_data hq hi).2.2
    have hb' := (window_secondary_data hq' hi').2.2
    have hj := window_index_le_size q.1
    have hj' := window_index_le_size q'.1
    have hindex : index q.1 = index q'.1 := by
      rw [hrow] at hb
      omega
    exact Prod.ext (window_index_injective hindex) (hi.trans (hrow ▸ hi'.symm))
  have hS := Set.ncard_le_ncard_of_injOn _ hmap hinj
  have hnodup : secondary.Nodup := (window_queries_nodup W).filter _
  have hlength : secondary.length ≤ C.ncard + H := by
    have hcard : S.ncard = secondary.length := by
      rw [show S = (secondary.toFinset : Set _) from rfl, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hnodup]
    rw [← hcard]
    exact hS.trans ((Set.ncard_union_le C extra).trans (Nat.add_le_add_left hextra _))
  have hlengthR : (secondary.length : ℝ) ≤ (C.ncard : ℝ) + H := by
    exact_mod_cast hlength
  have hbound : (secondary.length : ℝ) ≤ (H : ℝ) + 2 * W.w := by linarith
  change secondary.length ≤ ⌈(H : ℝ) + 2 * W.w⌉₊
  exact_mod_cast hbound.trans (Nat.le_ceil _)

end LuceCycles.TwoPaths
