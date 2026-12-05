-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Schedule

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ}
variable {G H : PartialGraph n} {v u a r : Fin n}

theorem revealed_edge_iff {keep : Fin n → Fin n → Prop} :
    (revealEdges σ keep).edge u = some r ↔ σ u = r ∧ keep u r := by
  classical
  change (if keep u (σ u) then some (σ u) else none) = some r ↔ _
  by_cases h : keep u (σ u)
  · simp only [if_pos h, Option.some.injEq]
    exact ⟨fun e => ⟨e, e ▸ h⟩, And.left⟩
  · simp only [if_neg h, reduceCtorEq, false_iff]
    rintro ⟨e, hr⟩
    exact h (e.symm ▸ hr)

theorem rank_coordinate_primary {arr : Arrangement} (hp : windowPart arr r = 0) :
    windowCoordinate arr r = some (index r) := by
  cases arr with
  | fastFirst => rfl
  | fastLast =>
    by_cases h : index r ≤ n / 2
    · simp [windowPart, h] at hp
    · by_cases hh : index r ≤ n - n / 2
      · simp [windowPart, h, hh] at hp
      · simp [windowCoordinate, h, Nat.lt_of_not_ge hh]

theorem rank_coordinate_secondary (hp : windowPart .fastLast r = 1) :
    windowCoordinate .fastLast r = some (n + 1 - index r) := by
  by_cases h : index r ≤ n / 2
  · simp [windowCoordinate, h]
  · by_cases hh : index r ≤ n - n / 2 <;> simp [windowPart, h, hh] at hp

theorem cut_edge_coordinate {arr : Arrangement} {j : ℕ} {b : Fin n → ℕ}
    (hd : respectsDeadlines b σ) (he : (cutGraph arr j b σ).edge u = some r) :
    ∃ a, windowCoordinate arr r = some a ∧ j < a := by
  obtain ⟨e, hp | ⟨rfl, hp, hb⟩⟩ := revealed_edge_iff.mp he
  · exact ⟨index r, rank_coordinate_primary hp.1, hp.2⟩
  · have h := hd u
    rw [e] at h
    have hr : index r ≤ n := Nat.succ_le_of_lt r.isLt
    have hpos : 0 < index r := Nat.succ_pos _
    exact ⟨n + 1 - index r, rank_coordinate_secondary hp, by omega⟩

theorem secondary_edge_coordinate {j i : Fin n} {b : Fin n → ℕ}
    (hd : respectsDeadlines b σ) (hj : windowPart .fastLast j = 0)
    (he : (secondaryGraph j i b σ).edge u = some r) :
    ∃ a, windowCoordinate .fastLast r = some a ∧ index j ≤ a := by
  rcases extendGraph_edge.mp he with he | ⟨_, hk, eq⟩
  · obtain ⟨a, ha, hlt⟩ := cut_edge_coordinate hd he
    exact ⟨a, ha, hlt.le⟩
  · rcases hk with h | ⟨hp, hb, _⟩
    · rw [eq] at h
      rw [h]
      exact ⟨index j, rank_coordinate_primary hj, le_rfl⟩
    · have h := hd u
      rw [hb, eq] at h
      have hr : index j ≤ n := Nat.succ_le_of_lt j.isLt
      exact ⟨n + 1 - index r, rank_coordinate_secondary (eq ▸ hp), by omega⟩

theorem marked_has_incoming (hi : BothIncoming W G)
    (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n))) : ¬ FreeSlot G v := by
  have hm : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
  rcases hm with rfl | rfl
  · exact hi.1
  · exact hi.2

theorem incoming_extends (ext : GraphExtends G H) (hin : ¬ FreeSlot G v) : ¬ FreeSlot H v :=
  fun h => hin (fun i he => h i (ext i v he))

theorem head_has_incoming (hv : ¬ FreeSlot G v) (hh : openHead G v = some a) :
    ¬ FreeSlot G a := by
  intro ha
  have e := freeSlot_reaches_eq ha (head_spec hh).2
  exact hv (e.symm ▸ ha)

theorem window_mark_geometry (sc : ScheduleConsistency) : MarkedIncomingGeometry := by
  intro n W s₁ σ hR hr hf qs checkpoint hsurv
  have hi := no_checkpoint_failure hsurv
  have hsc := sc W s₁ σ hR hr hf
  have hd : respectsDeadlines W.b σ := hf.2.1
  refine ⟨?_, ?_⟩
  · intro v hv j hlo hhi G
    have hle : checkpoint ≤ cutDepth qs j := cut_depth_antitone hhi
    have hi' := incoming_extends (state_extends hle (cut_depth_le_length qs j))
      (marked_has_incoming hi hv)
    constructor
    · intro u hu sing
      have e := singleton_component_eq sing hu
      exact hi' (e.symm ▸ sing.2)
    · intro h hh
      have hin := head_has_incoming hi' hh
      obtain ⟨a, ha⟩ : ∃ a, G.edge a = some h := by
        simpa only [FreeSlot, not_forall, not_not] using hin
      change (windowState W σ (cutDepth qs j)).edge a = some h at ha
      rw [hsc.1 j hlo (hhi.trans (by omega))] at ha
      exact cut_edge_coordinate hd ha
  · intro t ht v hv h hh
    have hi' := incoming_extends (state_extends ht t.isLt.le) (marked_has_incoming hi hv)
    have hin := head_has_incoming hi' hh
    obtain ⟨a, ha⟩ : ∃ a, (windowState W σ t.val).edge a = some h := by
      simpa only [FreeSlot, not_forall, not_not] using hin
    have hq := hsc.2.2 t
    dsimp only at hq
    cases he : (qs.get t).2 with
    | none =>
      change ((windowQueries W).get t).2 = none at he
      rw [he] at hq
      rw [hq.1] at ha
      obtain ⟨k, hk, hlt⟩ := cut_edge_coordinate hd ha
      exact ⟨k, hk, hlt.le⟩
    | some i =>
      change ((windowQueries W).get t).2 = some i at he
      rw [he] at hq
      rw [hq.2.1] at ha
      have hb := query_rank_bounds hr t
      have range := cut_supply_range hr (Nat.le_of_lt hb.1) hb.2
      have hj : windowPart .fastLast ((windowQueries W).get t).1 = 0 := by
        have hlow := range.1
        rw [hq.1, if_neg (by decide : Arrangement.fastLast ≠ .fastFirst)] at hlow
        unfold windowPart
        have hgt : n - n / 2 < index ((windowQueries W).get t).1 := by
          have hn : n / 2 ≤ n := by omega
          omega
        have hgt' : n / 2 < index ((windowQueries W).get t).1 := by omega
        simp only [if_neg (Nat.not_le_of_lt hgt), if_neg (Nat.not_le_of_lt hgt')]
      obtain ⟨k, hk, hle⟩ := secondary_edge_coordinate hd hj ha
      exact ⟨k, by rw [hq.1]; exact hk, hle⟩

end LuceCycles.TwoPaths.MarkedPaths
