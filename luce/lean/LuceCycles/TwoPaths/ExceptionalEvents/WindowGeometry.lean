-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.Tier2.Paths

namespace LuceCycles.TwoPaths

theorem window_index_le_size {n : ℕ} (j : Fin n) : index j ≤ n := j.isLt

theorem window_index_injective {n : ℕ} : Function.Injective (@index n) := by
  intro i j hij
  exact Fin.ext (Nat.add_right_cancel hij)

theorem window_query_rank_bounds {n : ℕ} {W : WindowData n} {q : WindowQuery n}
    (hq : q ∈ windowQueries W) :
    index q.1 ≤ W.s₂ + W.R ∧ W.s₂ + W.R < index q.1 + (W.N + 2 * W.R) := by
  unfold windowQueries shortWindowQueries at hq
  obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
  have he : q.1 = j := by
    rcases List.mem_cons.mp hq with rfl | h
    · rfl
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      rfl
  rw [he]
  exact of_decide_eq_true (List.mem_filter.mp hj).2

theorem window_secondary_data {n : ℕ} {W : WindowData n} {q : WindowQuery n} {i : Fin n}
    (hq : q ∈ windowQueries W) (hi : q.2 = some i) :
    W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i = n + 1 - index q.1 := by
  unfold windowQueries shortWindowQueries at hq
  obtain ⟨j, _, hq⟩ := List.mem_flatMap.mp hq
  rcases List.mem_cons.mp hq with he | hm
  · simp [he] at hi
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    simp only [Option.some.injEq] at hi
    subst u
    split at hu
    · rename_i ha
      exact ⟨ha, of_decide_eq_true (List.mem_filter.mp hu).2⟩
    · simp at hu

theorem window_queries_nodup {n : ℕ} (W : WindowData n) : (windowQueries W).Nodup := by
  unfold windowQueries shortWindowQueries
  apply List.nodup_flatMap.mpr
  constructor
  · intro j hj
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp
    · apply List.Nodup.map (f := fun i => (j, some i))
      · intro i k h
        exact Option.some.inj (congrArg Prod.snd h)
      · split
        · exact (List.nodup_finRange _).filter _
        · exact List.nodup_nil
  · have h := (List.nodup_finRange n).reverse.filter (fun j =>
      decide (index j ≤ W.s₂ + W.R ∧ W.s₂ + W.R < index j + (W.N + 2 * W.R)))
    apply h.imp
    intro j k hjk q hq hq'
    have fst (a : Fin n) (l : List (Fin n))
        (hm : q ∈ (a, none) :: l.map (fun i => (a, some i))) : q.1 = a := by
      rcases List.mem_cons.mp hm with he | he
      · exact congrArg Prod.fst he
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        rfl
    exact hjk ((fst _ _ hq').symm.trans (fst _ _ hq))

theorem window_query_supply_range {n : ℕ} {W : WindowData n} {s₁ : ℕ} {q : WindowQuery n}
    (hW : WindowRange W s₁) (hq : q ∈ windowQueries W) :
    SupplyRange W.arr n W.R (index q.1) := by
  obtain ⟨h₁, h₂⟩ := window_query_rank_bounds hq
  exact hW.2.2.2.2.2 _ (by omega) (by omega)

theorem fastLast_part_primary {n : ℕ} (r : Fin n) :
    windowPart .fastLast r = 0 ↔ n - n / 2 < index r := by
  by_cases hl : index r ≤ n / 2 <;> by_cases hm : index r ≤ n - n / 2 <;>
    simp [windowPart, hl, hm] <;> omega

theorem fastLast_part_secondary {n : ℕ} (r : Fin n) :
    windowPart .fastLast r = 1 ↔ index r ≤ n / 2 := by
  by_cases hl : index r ≤ n / 2 <;> by_cases hm : index r ≤ n - n / 2 <;>
    simp [windowPart, hl, hm]

theorem cut_edge_iff {n : ℕ} {arr : Arrangement} {j : ℕ} {b : Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} {u r : Fin n} :
    (cutGraph arr j b σ).edge u = some r ↔
      σ u = r ∧ ((windowPart arr r = 0 ∧ j < index r) ∨
        (arr = .fastLast ∧ windowPart arr r = 1 ∧ b u ≤ n - j)) := by
  classical
  simp only [cutGraph, revealEdges]
  split
  · rename_i h
    constructor
    · intro he
      have he' := Option.some.inj he
      exact ⟨he', he' ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · rename_i h
    constructor
    · intro he
      cases he
    · rintro ⟨rfl, hk⟩
      exact (h hk).elim

theorem secondary_edge_iff {n : ℕ} {j i : Fin n} {b : Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} {u r : Fin n} :
    (secondaryGraph j i b σ).edge u = some r ↔
      σ u = r ∧
        (((windowPart .fastLast r = 0 ∧ index j < index r) ∨
          (windowPart .fastLast r = 1 ∧ b u ≤ n - index j)) ∨
          (r = j ∨ (windowPart .fastLast r = 1 ∧ b u = n + 1 - index j ∧ u < i))) := by
  unfold secondaryGraph
  rw [Tier2.extendGraph_edge]
  constructor
  · rintro (h | ⟨_, h, rfl⟩)
    · obtain ⟨he, hk⟩ := cut_edge_iff.mp h
      exact ⟨he, Or.inl (by simpa using hk)⟩
    · exact ⟨rfl, Or.inr h⟩
  · rintro ⟨rfl, hk | hk⟩
    · exact Or.inl (cut_edge_iff.mpr ⟨rfl, by simpa using hk⟩)
    · by_cases hf : FreeLabel (cutGraph .fastLast (index j) b σ) u
      · exact Or.inr ⟨hf, hk, rfl⟩
      · left
        cases he : (cutGraph .fastLast (index j) b σ).edge u with
        | none => exact (hf he).elim
        | some a => rw [(cut_edge_iff.mp he).1]

end LuceCycles.TwoPaths
