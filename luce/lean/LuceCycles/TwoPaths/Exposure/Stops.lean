-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Exposure.Nodes

namespace LuceCycles.TwoPaths.Exposure

section Scan

variable {n : ℕ} {W : WindowData n} {σ π : Equiv.Perm (Fin n)}

private noncomputable def testedPrefix (W : WindowData n) (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    Option (StopPosition × StopKind) :=
  (List.range (t + 1)).findSome? (stopAtDepth W σ (startGraph W σ) (windowQueries W))

private theorem firstStop_from_prefix :
    firstStop W σ = (testedPrefix W σ (windowQueries W).length).getD
      (.atCut (windowQueries W).length, .endOfWindow) := rfl

private theorem initial_kind {G : PartialGraph n} {k : StopKind}
    (h : initialStop W G = some k) : k ≠ .endOfWindow := by
  classical
  unfold initialStop at h
  split at h <;> first | cases h; decide | skip
  split at h <;> first | cases h; decide | skip
  split at h <;> first | cases h; decide | skip
  split at h
  · cases h
    decide
  · cases h

private theorem answer_kind {G : PartialGraph n} {qs : List (WindowQuery n)} {u : ℕ}
    {k : StopKind} (h : stopAfter W σ G qs u = some k) : k ≠ .endOfWindow := by
  classical
  unfold stopAfter at h
  split at h <;> first | cases h; decide | skip
  split at h <;> first | cases h; decide | skip
  split at h
  · cases h
    decide
  · cases h

private theorem before_position {G : PartialGraph n} {qs : List (WindowQuery n)}
    {u : ℕ} {p : StopPosition × StopKind} (h : stopBefore W σ G qs u = some p) :
    p.1.depth = u ∧ p.2 ≠ .endOfWindow := by
  classical
  unfold stopBefore at h
  split at h
  · cases h
    exact ⟨rfl, fun hn => StopKind.noConfusion hn⟩
  · split at h <;> split at h <;> cases h <;> exact ⟨rfl, fun hn => StopKind.noConfusion hn⟩

private theorem tested_position {u : ℕ} {p : StopPosition × StopKind}
    (h : stopAtDepth W σ (startGraph W σ) (windowQueries W) u = some p) :
    p.1.depth = u ∧ p.2 ≠ .endOfWindow := by
  cases u with
  | zero =>
      cases hi : initialStop W (startGraph W σ) with
      | none => exact before_position (by simpa [stopAtDepth, hi] using h)
      | some k =>
          simp only [stopAtDepth, hi, Option.map_some, Option.orElse_some, Option.some.injEq] at h
          subst p
          exact ⟨rfl, initial_kind hi⟩
  | succ u =>
      cases he : stopAfter W σ (startGraph W σ) (windowQueries W) u with
      | none => exact before_position (by simpa [stopAtDepth, he] using h)
      | some k =>
          simp only [stopAtDepth, he, Option.map_some, Option.orElse_some, Option.some.injEq] at h
          subst p
          exact ⟨rfl, answer_kind he⟩

private theorem full_stop_of_prefix {t : ℕ} {p : StopPosition × StopKind}
    (ht : t ≤ (windowQueries W).length) (h : testedPrefix W σ t = some p) :
    firstStop W σ = p := by
  have hp : List.range (t + 1) <+: List.range ((windowQueries W).length + 1) := by
    rw [List.prefix_iff_eq_take, List.length_range, List.take_range, Nat.min_eq_left (by omega)]
  have he := hp.findSome?_eq_some h
  change testedPrefix W σ (windowQueries W).length = some p at he
  simp only [firstStop_from_prefix, he, Option.getD_some]

private theorem depth_of_prefix {t : ℕ} {p : StopPosition × StopKind}
    (h : testedPrefix W σ t = some p) : p.1.depth ≤ t ∧ p.2 ≠ .endOfWindow := by
  obtain ⟨u, hu, hp⟩ := List.exists_of_findSome?_eq_some h
  have hmem : u < t + 1 := List.mem_range.mp hu
  obtain ⟨he, hk⟩ := tested_position hp
  exact ⟨by omega, hk⟩

private theorem survives_iff_no_test {t : ℕ} (ht : t ≤ (windowQueries W).length) :
    σ ∈ SurvivesThrough W t ↔ testedPrefix W σ t = none := by
  cases h : testedPrefix W σ t with
  | some p =>
      have he := full_stop_of_prefix ht h
      obtain ⟨hd, hk⟩ := depth_of_prefix h
      simp [SurvivesThrough, Survives, he, hk, Nat.not_lt_of_ge hd]
  | none =>
      constructor
      · intro _
        rfl
      intro _
      change (firstStop W σ).2 = .endOfWindow ∨ t < (firstStop W σ).1.depth
      cases he : testedPrefix W σ (windowQueries W).length with
      | none => exact Or.inl (by rw [firstStop_from_prefix, he]; rfl)
      | some p =>
          apply Or.inr
          rw [firstStop_from_prefix, he, Option.getD_some]
          obtain ⟨u, _, hp⟩ := List.exists_of_findSome?_eq_some he
          obtain ⟨hd, _⟩ := tested_position hp
          have hn := List.findSome?_eq_none_iff.mp h
          by_contra! ht'
          have hz := hn u (List.mem_range.mpr (by omega))
          simp [hp] at hz

private theorem entered_iff_survives {t : ℕ} :
    EnteredQuery W σ t ↔ t < (windowQueries W).length ∧ σ ∈ SurvivesThrough W t := by
  constructor
  · rintro ⟨ht, hd⟩
    exact ⟨ht, Or.inr hd⟩
  · rintro ⟨ht, h | h⟩
    · refine ⟨ht, ?_⟩
      change (firstStop W σ).2 = .endOfWindow at h
      cases he : testedPrefix W σ (windowQueries W).length with
      | none => simpa [firstStop_from_prefix, he, StopPosition.depth] using ht
      | some p =>
          have hk := (depth_of_prefix he).2
          exact (hk (by simpa [firstStop_from_prefix, he] using h)).elim
    · exact ⟨ht, h⟩

theorem entered_query_guard (t : Fin (windowQueries W).length) (h : EnteredQuery W σ t.val) :
    MarkedTestsPass W (windowState W σ t.val) ((windowQueries W).get t) := by
  classical
  have hp := (survives_iff_no_test t.isLt.le).mp (entered_iff_survives.mp h).2
  have hn := List.findSome?_eq_none_iff.mp hp t.val (List.mem_range.mpr (by omega))
  simp only [stopAtDepth, Option.orElse_eq_or, Option.or_eq_none_iff] at hn
  have hb := hn.2
  unfold stopBefore at hb
  split at hb
  · cases hb
  · rw [dif_pos t.isLt] at hb
    split at hb
    next hg => exact (guardTest_iff W σ (startGraph W σ) (windowQueries W) t).mp hg
    next => cases hb

private theorem tests_eq_of_graphs {u : ℕ} (hu : u ≤ (windowQueries W).length)
    (hg : ∀ v ≤ u, windowState W σ v = windowState W π v) :
    stopAtDepth W σ (startGraph W σ) (windowQueries W) u =
      stopAtDepth W π (startGraph W π) (windowQueries W) u := by
  classical
  have hstate : stateAt σ (startGraph W σ) (windowQueries W) u =
      stateAt π (startGraph W π) (windowQueries W) u := hg u le_rfl
  have hzero : startGraph W σ = startGraph W π := by
    simpa [windowState, stateAt] using hg 0 (Nat.zero_le _)
  have hb : stopBefore W σ (startGraph W σ) (windowQueries W) u =
      stopBefore W π (startGraph W π) (windowQueries W) u := by
    by_cases he : u = cutDepth (windowQueries W) (W.s₂ - W.R)
    · subst u
      simp only [stopBefore, incomingTest, guardTest, hstate]
      rfl
    · simp only [stopBefore, he, false_and, if_false, guardTest, hstate]
      rfl
  cases u with
  | zero =>
      simp only [stopAtDepth, hb]
      rw [hzero]
  | succ u =>
      let t : Fin (windowQueries W).length := ⟨u, by omega⟩
      have hm (τ : Equiv.Perm (Fin n)) := propext
        (mergerTest_iff W τ (startGraph W τ) (windowQueries W) t)
      have hc (τ : Equiv.Perm (Fin n)) := propext
        (closureTest_iff W τ (startGraph W τ) (windowQueries W) t)
      have hs (τ : Equiv.Perm (Fin n)) := propext
        (switchTest_iff W τ (startGraph W τ) (windowQueries W) t)
      simp only [stopAtDepth, hb, stopAfter]
      rw [show t.val = u from rfl] at hm hc hs
      simp only [hm, hc, hs, hstate]

private theorem scan_congr {α β : Type*} (xs : List α) {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
      simp only [List.findSome?_cons, h u (List.mem_cons_self ..),
        ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-- Tests at or before an exposed depth are functions of its revealed graph. -/
theorem observed_window_tests : WindowTestsObservable := by
  intro n W s₁ t σ π _ _ ht hσ hπ he
  have hg (u : ℕ) (hu : u ≤ t) : windowState W σ u = windowState W π u :=
    earlier_graph_eq hσ hπ hu (he.symm ▸ window_state_completes hπ t)
  have hscan : testedPrefix W σ t = testedPrefix W π t := by
    unfold testedPrefix
    apply scan_congr
    intro u hu
    have hu' := List.mem_range.mp hu
    exact tests_eq_of_graphs (by omega) (fun v hv => hg v (by omega))
  have hs : σ ∈ SurvivesThrough W t ↔ π ∈ SurvivesThrough W t := by
    rw [survives_iff_no_test ht, survives_iff_no_test ht, hscan]
  refine ⟨hs, by simp only [entered_iff_survives, hs], ?_⟩
  intro hn
  cases hp : testedPrefix W σ t with
  | none => exact (hn ((survives_iff_no_test ht).mpr hp)).elim
  | some p => exact (full_stop_of_prefix ht hp).trans (full_stop_of_prefix ht (hscan ▸ hp)).symm

end Scan

end LuceCycles.TwoPaths.Exposure
