-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Exposure

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ}

/-- A query has the primary rank of its batch, and a secondary row is
scheduled at its own deadline (9.8c, 3158–3169). -/
theorem mem_window_queries {q : WindowQuery n} :
    q ∈ windowQueries W ↔
      index q.1 ≤ W.s₂ + W.R ∧ W.s₂ + W.R < index q.1 + (W.N + 2 * W.R) ∧
      match q.2 with
      | none => True
      | some i => W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i = n + 1 - index q.1 := by
  rcases q with ⟨rank, row⟩
  unfold windowQueries shortWindowQueries
  simp only [List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_finRange,
    true_and, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq]
  cases row with
  | none =>
    simp [List.mem_map]
  | some i =>
    cases W.arr <;> simp [List.mem_map, and_assoc, and_left_comm, and_comm]

theorem query_order : (windowQueries W).Pairwise (fun a b => index b.1 ≤ index a.1) := by
  unfold windowQueries shortWindowQueries
  rw [List.pairwise_flatMap]
  have rank_eq (j : Fin n) (q : WindowQuery n)
      (hq : q ∈ (j, none) ::
        (if W.arr = .fastLast then (List.finRange n).filter (fun i =>
          decide (W.rows i = 1 ∧ W.b i = n + 1 - index j)) else []).map
            (fun i => (j, some i))) : q.1 = j := by
    rcases List.mem_cons.mp hq with rfl | hm
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      rfl
  constructor
  · intro a _
    apply List.Pairwise.imp_of_mem (R := fun _ _ => True)
    · exact fun h₁ h₂ _ => by rw [rank_eq a _ h₁, rank_eq a _ h₂]
    · exact List.pairwise_iff_getElem.mpr (by intros; trivial)
  · have order : ((List.finRange n).reverse.filter (fun j =>
        decide (index j ≤ W.s₂ + W.R ∧ W.s₂ + W.R < index j + (W.N + 2 * W.R)))).Pairwise
        (fun a b => b < a) :=
      (List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)).filter _
    apply order.imp
    intro a b hab x hx y hy
    rw [rank_eq a _ hx, rank_eq b _ hy]
    exact Nat.succ_le_succ (Nat.le_of_lt hab)

private theorem depth_indexes_prefix {qs : List (WindowQuery n)}
    (horder : qs.Pairwise (fun a b => index b.1 ≤ index a.1)) (j t : ℕ) (ht : t < qs.length) :
    t < cutDepth qs j ↔ j < index qs[t].1 := by
  induction qs generalizing t with
  | nil => simp at ht
  | cons q qs ih =>
    rw [List.pairwise_cons] at horder
    by_cases hq : j < index q.1
    · cases t with
      | zero => simp [cutDepth, hq]
      | succ t =>
        simpa [cutDepth, hq, Nat.succ_lt_succ_iff] using
          ih horder.2 t (Nat.lt_of_succ_lt_succ ht)
    · have hnone : qs.filter (fun a => decide (j < index a.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simpa using fun h : j < index a.1 => hq (h.trans_le (horder.1 a ha))
      cases t with
      | zero => simp [cutDepth, hq, hnone]
      | succ t =>
        have ht' : t < qs.length := Nat.lt_of_succ_lt_succ ht
        have hn : ¬ j < index qs[t].1 :=
          fun h => hq (h.trans_le (horder.1 _ (List.getElem_mem ht')))
        simp [cutDepth, hq, hnone, hn]

theorem depth_query_iff (j : ℕ) (t : Fin (windowQueries W).length) :
    t.val < cutDepth (windowQueries W) j ↔ j < index ((windowQueries W).get t).1 :=
  depth_indexes_prefix query_order j _ t.isLt

theorem cut_depth_le_length (qs : List (WindowQuery n)) (j : ℕ) :
    cutDepth qs j ≤ qs.length := List.length_filter_le _ _

theorem cut_depth_antitone : Antitone (cutDepth (windowQueries W)) := by
  intro j k hjk
  unfold cutDepth
  induction windowQueries W with
  | nil => simp
  | cons q qs ih =>
    by_cases hk : k < index q.1
    · have hj := hjk.trans_lt hk
      simpa [hk, hj] using ih
    · by_cases hj : j < index q.1
      · simp [hk, hj]
        omega
      · simpa [hk, hj] using ih

theorem window_subtractions (hr : WindowRange W s₁) :
    W.R + W.N ≤ W.s₂ ∧ W.s₂ + W.R ≤ n := by
  obtain ⟨_, _, _, _, _, h⟩ := hr
  have low := (h ((W.s₂ : ℤ) - W.R - W.N) le_rfl (by omega)).1
  have high := (h ((W.s₂ : ℤ) + W.R) (by omega) le_rfl).2
  cases ha : W.arr <;> simp [ha] at low <;> omega

theorem cut_supply_range (hr : WindowRange W s₁) {j : ℕ}
    (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R) :
    SupplyRange W.arr n W.R (j : ℤ) := by
  have hsub := (window_subtractions hr).1
  exact hr.2.2.2.2.2 j (by omega) (by omega)

theorem query_rank_bounds (hr : WindowRange W s₁) (t : Fin (windowQueries W).length) :
    W.s₂ - W.R - W.N < index ((windowQueries W).get t).1 ∧
      index ((windowQueries W).get t).1 ≤ W.s₂ + W.R := by
  obtain ⟨hhi, hlo, _⟩ := mem_window_queries.mp (List.get_mem _ _ :
    (windowQueries W).get t ∈ windowQueries W)
  have hsub := (window_subtractions hr).1
  omega

theorem start_cut_bounds (hr : WindowRange W s₁) {j L : ℕ}
    (hj : j ∈ startCuts (W.s₂ - W.R) W.N L) :
    0 < L ∧ W.s₂ - W.R - W.N ≤ j - L ∧ j ≤ W.s₂ - W.R ∧ L ≤ j := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  have hk' := List.mem_range.mp hk
  have hL : 0 < L := by
    by_contra! h
    have : L = 0 := by omega
    simp [this] at hk'
  have hmul : (k + 1) * L ≤ W.N :=
    (Nat.le_div_iff_mul_le hL).mp (Nat.succ_le_of_lt hk')
  have hsub := (window_subtractions hr).1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem primary_rank_slot {j : ℕ} (hr : WindowRange W s₁)
    (hlo : W.s₂ - W.R - W.N < j) (hhi : j ≤ W.s₂ + W.R) :
    ∃ t : Fin (windowQueries W).length,
      index ((windowQueries W).get t).1 = j ∧ ((windowQueries W).get t).2 = none := by
  have hjn := (window_subtractions hr).2
  have hsub := (window_subtractions hr).1
  let r : Fin n := ⟨j - 1, by omega⟩
  have hindex : index r = j := by change (j - 1) + 1 = j; omega
  have hm : (r, none) ∈ windowQueries W := by
    apply mem_window_queries.mpr
    change index r ≤ _ ∧ _ < index r + _ ∧ True
    exact ⟨hindex.symm ▸ hhi, by rw [hindex]; omega, trivial⟩
  obtain ⟨t, ht⟩ := List.mem_iff_get.mp hm
  exact ⟨t, by rw [ht]; exact ⟨hindex, rfl⟩⟩

/-- The full interval contains an answer at its ending batch. -/
theorem interval_has_answer (hr : WindowRange W s₁) {j L : ℕ}
    (hj : j ∈ startCuts (W.s₂ - W.R) W.N L) :
    cutDepth (windowQueries W) j < cutDepth (windowQueries W) (j - L) := by
  obtain ⟨hL, hlo, hhi, hjL⟩ := start_cut_bounds hr hj
  obtain ⟨t, ht, _⟩ := primary_rank_slot hr (j := j) (by omega) (by omega)
  have earlier : ¬ t.val < cutDepth (windowQueries W) j := by
    rw [depth_query_iff, ht]
    exact Nat.lt_irrefl _
  have later : t.val < cutDepth (windowQueries W) (j - L) := by
    rw [depth_query_iff, ht]
    omega
  omega

end LuceCycles.TwoPaths.MarkedPaths
