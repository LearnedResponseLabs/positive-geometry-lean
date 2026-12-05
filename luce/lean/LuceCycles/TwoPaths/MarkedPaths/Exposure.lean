-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Dynamics

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {v : Fin n}

private theorem first_present {α : Type*} {f : ℕ → Option α} {xs : List ℕ} {a : α}
    (hs : xs.Pairwise (· < ·)) (ha : xs.findSome? f = some a) :
    ∃ k ∈ xs, f k = some a ∧ ∀ j ∈ xs, j < k → f j = none := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    cases e : f x with
    | some b =>
      simp [e] at ha
      subst b
      refine ⟨x, by simp, e, ?_⟩
      intro j hj hjx
      rcases List.mem_cons.mp hj with rfl | hm
      · exact (Nat.lt_irrefl _ hjx).elim
      · exact (Nat.lt_asymm hjx (hs.1 j hm)).elim
    | none =>
      obtain ⟨k, hk, hka, hprev⟩ := ih hs.2 (by simpa [e] using ha)
      refine ⟨k, List.mem_cons_of_mem _ hk, hka, ?_⟩
      intro j hj hjk
      rcases List.mem_cons.mp hj with rfl | hm
      · exact e
      · exact hprev j hm hjk

private theorem before_stop_position {G : PartialGraph n} {qs : List (WindowQuery n)} {t : ℕ}
    {s : StopPosition × StopKind} (hs : stopBefore W σ G qs t = some s) :
    s.1.depth = t ∧ s.2 = .failure := by
  classical
  unfold stopBefore at hs
  split at hs
  · cases hs
    exact ⟨rfl, rfl⟩
  · split at hs
    · split at hs
      · contradiction
      · cases hs
        exact ⟨rfl, rfl⟩
    · split at hs
      · contradiction
      · cases hs
        exact ⟨rfl, rfl⟩

private theorem at_stop_position {G : PartialGraph n} {qs : List (WindowQuery n)} {t : ℕ}
    {s : StopPosition × StopKind} (hs : stopAtDepth W σ G qs t = some s) :
    s.1.depth = t ∧ s.2 ≠ .endOfWindow := by
  classical
  have before (hb : stopBefore W σ G qs t = some s) :
      s.1.depth = t ∧ s.2 ≠ .endOfWindow :=
    ⟨(before_stop_position hb).1, by rw [(before_stop_position hb).2]; decide⟩
  cases t with
  | zero =>
    cases hi : initialStop W G with
    | none => exact before (by simpa [stopAtDepth, hi] using hs)
    | some k =>
      have he : (StopPosition.initial, k) = s := by simpa [stopAtDepth, hi] using hs
      subst s
      refine ⟨rfl, ?_⟩
      unfold initialStop at hi
      repeat' first | split at hi | contradiction
      all_goals cases hi; decide
  | succ t =>
    cases ha : stopAfter W σ G qs t with
    | none => exact before (by simpa [stopAtDepth, ha] using hs)
    | some k =>
      have he : (StopPosition.afterQuery t, k) = s := by simpa [stopAtDepth, ha] using hs
      subst s
      refine ⟨rfl, ?_⟩
      unfold stopAfter at ha
      repeat' first | split at ha | contradiction
      all_goals cases ha; simp

theorem first_stop_scan (W : WindowData n) (σ : Perm (Fin n)) :
    let test := stopAtDepth W σ (startGraph W σ) (windowQueries W)
    (σ ∈ Survives W ∧ (firstStop W σ).1.depth = (windowQueries W).length ∧
      (∀ t ≤ (windowQueries W).length, test t = none)) ∨
    (σ ∉ Survives W ∧ (firstStop W σ).1.depth ≤ (windowQueries W).length ∧
      test (firstStop W σ).1.depth = some (firstStop W σ) ∧
      (∀ t < (firstStop W σ).1.depth, test t = none)) := by
  dsimp only
  let f := stopAtDepth W σ (startGraph W σ) (windowQueries W)
  let depths := List.range ((windowQueries W).length + 1)
  change _ ∨ (σ ∉ Survives W ∧ _ ∧ f _ = _ ∧ _)
  cases e : depths.findSome? f with
  | none =>
    have stop : firstStop W σ = (.atCut (windowQueries W).length, .endOfWindow) := by
      unfold firstStop
      change (depths.findSome? f).getD _ = _
      rw [e]
      rfl
    exact Or.inl ⟨show (firstStop W σ).2 = _ by rw [stop],
      by rw [stop]; rfl, fun t ht => List.findSome?_eq_none_iff.mp e t (List.mem_range.mpr (by omega))⟩
  | some s =>
    obtain ⟨k, hk, htest, hprev⟩ := first_present List.pairwise_lt_range e
    have stop : firstStop W σ = s := by
      unfold firstStop
      change (depths.findSome? f).getD _ = _
      rw [e]
      rfl
    obtain ⟨hdepth, hkind⟩ := at_stop_position htest
    have hbound : k ≤ (windowQueries W).length := by
      exact Nat.le_of_lt_succ (List.mem_range.mp hk)
    refine Or.inr ⟨?_, ?_, ?_, ?_⟩
    · change (firstStop W σ).2 ≠ _
      rwa [stop]
    · rwa [stop, hdepth]
    · rwa [stop, hdepth]
    · intro t ht
      rw [stop, hdepth] at ht
      exact hprev t (List.mem_range.mpr (by omega)) ht

theorem survives_mono {start finish : ℕ} (hle : start ≤ finish)
    (hs : σ ∈ SurvivesThrough W finish) : σ ∈ SurvivesThrough W start :=
  hs.elim Or.inl (fun ht => Or.inr (lt_of_le_of_lt hle ht))

theorem survives_local {t : ℕ} (ht : t ≤ (windowQueries W).length)
    (hs : σ ∈ SurvivesThrough W t) :
    stopAtDepth W σ (startGraph W σ) (windowQueries W) t = none := by
  rcases first_stop_scan W σ with ⟨_, _, h⟩ | ⟨hn, _, _, h⟩
  · exact h t ht
  · exact h t (hs.resolve_left hn)

theorem entered_survives {t : ℕ} (ht : EnteredQuery W σ t) : σ ∈ SurvivesThrough W t :=
  Or.inr ht.2

private theorem no_initial_stop (hs : σ ∈ SurvivesThrough W 0) :
    initialStop W (startGraph W σ) = none := by
  have ht := survives_local (Nat.zero_le _) hs
  cases e : initialStop W (startGraph W σ) with
  | none => rfl
  | some k => simp [stopAtDepth, e] at ht

private theorem no_answer_stop {t : ℕ} (ht : t + 1 ≤ (windowQueries W).length)
    (hs : σ ∈ SurvivesThrough W (t + 1)) :
    stopAfter W σ (startGraph W σ) (windowQueries W) t = none := by
  have ht' := survives_local ht hs
  cases e : stopAfter W σ (startGraph W σ) (windowQueries W) t with
  | none => rfl
  | some k => simp [stopAtDepth, e] at ht'

theorem no_checkpoint_failure (hs : σ ∈ SurvivesThrough W
    (cutDepth (windowQueries W) (W.s₂ - W.R))) :
    BothIncoming W (windowState W σ (cutDepth (windowQueries W) (W.s₂ - W.R))) := by
  classical
  let d := cutDepth (windowQueries W) (W.s₂ - W.R)
  have hle : d ≤ (windowQueries W).length := List.length_filter_le _ _
  change σ ∈ SurvivesThrough W d at hs
  have htest := survives_local hle hs
  have hbefore : stopBefore W σ (startGraph W σ) (windowQueries W) d = none := by
    cases e : d with
    | zero =>
      have hi := no_initial_stop (e ▸ hs)
      simpa [stopAtDepth, e, hi] using htest
    | succ t =>
      have ha := no_answer_stop (e ▸ hle) (e ▸ hs)
      simpa [stopAtDepth, e, ha] using htest
  by_contra hn
  have bad : ¬ incomingTest W σ (startGraph W σ) (windowQueries W) := hn
  simp [stopBefore, d, bad] at hbefore

theorem singleton_component_eq {G : PartialGraph n} {a b : Fin n}
    (h : IsSingleton G b) (p : SameComponent G a b) : a = b :=
  p.elim (freeSlot_reaches_eq h.2) (fun hr => (freeLabel_reaches_eq h.1 hr).symm)

theorem live_paths {t : ℕ} (hne : W.mark₁ ≠ W.mark₂) (ht : t ≤ (windowQueries W).length)
    (hs : σ ∈ SurvivesThrough W t) :
    ¬ SameComponent (windowState W σ t) W.mark₁ W.mark₂ ∧
      ¬ (ClosedComponent (windowState W σ t) W.mark₁ ∨
        ClosedComponent (windowState W σ t) W.mark₂) ∧
      ¬ SwitchReady W (windowState W σ t) := by
  classical
  cases t with
  | zero =>
    have hv : windowState W σ 0 = startGraph W σ := rfl
    rw [hv]
    have h := no_initial_stop hs
    unfold initialStop at h
    by_cases hsing : InitialSingleton W (startGraph W σ)
    · by_cases hc : ClosedComponent (startGraph W σ) W.mark₁
      · simp [hsing, hc] at h
      · by_cases hpass : SchedulePass W
        · have hnot : ¬ SwitchReady W (startGraph W σ) := by simpa [hsing, hc, hpass] using h
          exact ⟨fun p => hne (singleton_component_eq hsing p),
            fun p => p.elim hc (open_of_freeSlot hsing.2), hnot⟩
        · simp [hsing, hc, hpass] at h
    · simp [hsing] at h
  | succ t =>
    have h := no_answer_stop ht hs
    unfold stopAfter at h
    by_cases hm : mergerTest W σ (startGraph W σ) (windowQueries W) t
    · simp [hm] at h
    · by_cases hc : closureTest W σ (startGraph W σ) (windowQueries W) t
      · simp [hm, hc] at h
      · have hnot : ¬ switchTest W σ (startGraph W σ) (windowQueries W) t := by
          simpa [hm, hc] using h
        exact ⟨hm, hc, hnot⟩

theorem range_marks_distinct {s₁ : ℕ} (hr : WindowRange W s₁) : W.mark₁ ≠ W.mark₂ := by
  intro e
  have e' := hr.1.symm.trans ((congrArg (windowCoordinate W.arr) e).trans hr.2.1)
  exact (Nat.ne_of_gt hr.2.2.1) (Option.some.inj e')

theorem reveal_completion {keep : Fin n → Fin n → Prop} :
    σ ∈ completions (revealEdges σ keep) := by
  classical
  intro i r he
  change (if keep i (σ i) then some (σ i) else none) = some r at he
  split at he
  · exact Option.some.inj he
  · contradiction

theorem state_completion {t : ℕ} : σ ∈ completions (windowState W σ t) := by
  change σ ∈ completions (((windowQueries W).take t).foldl (revealWindowQuery σ) (startGraph W σ))
  have aux (qs : List (WindowQuery n)) (G : PartialGraph n) (hc : σ ∈ completions G) :
      σ ∈ completions (qs.foldl (revealWindowQuery σ) G) := by
    induction qs generalizing G with
    | nil => exact hc
    | cons q qs ih =>
      apply ih
      unfold revealWindowQuery
      split <;> exact extendGraph_completion hc _
  exact aux _ _ (show σ ∈ completions (startGraph W σ) from
    by unfold startGraph cutGraph; exact reveal_completion)

theorem state_after_query (t : Fin (windowQueries W).length) :
    windowState W σ (t.val + 1) =
      revealWindowQuery σ (windowState W σ t.val) ((windowQueries W).get t) := by
  unfold windowState stateAt
  rw [List.take_succ_eq_append_getElem t.isLt, List.foldl_append]
  rfl

theorem query_extends (G : PartialGraph n) (q : WindowQuery n) :
    GraphExtends G (revealWindowQuery σ G q) := by
  unfold revealWindowQuery
  split <;> exact extendGraph_extends _

theorem state_extends {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (windowQueries W).length) :
    GraphExtends (windowState W σ a) (windowState W σ b) := by
  induction b, hab using Nat.le_induction with
  | base => exact fun _ _ h => h
  | succ b hle ih =>
    have hlt : b < (windowQueries W).length := Nat.lt_of_succ_le hb
    rw [state_after_query ⟨b, hlt⟩]
    exact fun i r he => query_extends _ _ i r (ih hlt.le i r he)

theorem primary_as_edge (G : PartialGraph n) (q : WindowQuery n) (hq : q.2 = none) :
    revealWindowQuery σ G q = extendGraph G σ (fun u _ => u = answer σ q) := by
  have hreveal : revealEdges σ (fun _ r => r = q.1) =
      revealEdges σ (fun u _ => u = answer σ q) := by
    apply congrArg PartialGraph.mk
    funext u
    simp [answer, hq, Equiv.apply_eq_iff_eq_symm_apply]
  simp only [revealWindowQuery, hq, extendGraph, hreveal]

/-- The row and rank used by a query, in either arrangement. -/
def queryRow (σ : Perm (Fin n)) (q : WindowQuery n) : Fin n :=
  q.2.getD (answer σ q)

def queryRank (σ : Perm (Fin n)) (q : WindowQuery n) : Fin n :=
  if q.2.isSome then answer σ q else q.1

theorem query_as_edge (t : Fin (windowQueries W).length) :
    let q := (windowQueries W).get t
    windowState W σ (t.val + 1) =
      extendGraph (windowState W σ t.val) σ (fun u _ => u = queryRow σ q) := by
  dsimp only
  rw [state_after_query t]
  generalize (windowQueries W).get t = q
  cases hq : q.2 with
  | none => simpa [queryRow, hq] using primary_as_edge (σ := σ) (windowState W σ t.val) q hq
  | some i => simp [revealWindowQuery, queryRow, hq]

theorem query_row_image (q : WindowQuery n) : σ (queryRow σ q) = queryRank σ q := by
  cases hq : q.2 <;> simp [queryRow, queryRank, answer, hq]

theorem query_free_ends {s₁ : ℕ} (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length) :
    let q := (windowQueries W).get t
    let G := windowState W σ t.val
    FreeLabel G (queryRow σ q) ∧ FreeSlot G (queryRank σ q) := by
  dsimp only
  have hs := (sc W s₁ σ hR hr hf).2.2 t
  dsimp only at hs
  cases hq : ((windowQueries W).get t).2 with
  | none =>
    rw [hq] at hs
    unfold queryRow queryRank
    rw [hq]
    exact ⟨hs.2.2.2.2, hs.2.2.1⟩
  | some i =>
    rw [hq] at hs
    unfold queryRow queryRank
    rw [hq]
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩

theorem merger_at_answer (t : Fin (windowQueries W).length)
    (hm : firstStop W σ = (.afterQuery t.val, .merger)) :
    SameComponent (windowState W σ (t.val + 1)) W.mark₁ W.mark₂ := by
  classical
  rcases first_stop_scan W σ with ⟨hs, _, _⟩ | ⟨_, _, h, _⟩
  · change (firstStop W σ).2 = .endOfWindow at hs
    rw [hm] at hs
    cases hs
  · rw [hm] at h
    change (Option.map (fun k => (.afterQuery t.val, k))
      (stopAfter W σ (startGraph W σ) (windowQueries W) t.val)).orElse
      (fun _ => stopBefore W σ (startGraph W σ) (windowQueries W) (t.val + 1)) =
        some (.afterQuery t.val, .merger) at h
    cases e : stopAfter W σ (startGraph W σ) (windowQueries W) t.val with
    | none =>
      have hb := before_stop_position (s := (.afterQuery t.val, .merger))
        (by simpa [e] using h)
      cases hb.2
    | some k =>
      have hk : k = .merger := by simpa [e] using h
      subst k
      by_contra hn
      change ¬ mergerTest W σ (startGraph W σ) (windowQueries W) t.val at hn
      unfold stopAfter at e
      simp only [if_neg hn] at e
      split at e
      · cases e
      · split at e <;> cases e

end LuceCycles.TwoPaths.MarkedPaths
