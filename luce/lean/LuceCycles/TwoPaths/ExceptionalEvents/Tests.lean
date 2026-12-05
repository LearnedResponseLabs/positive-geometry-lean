-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.ExceptionalEvents.MarkedGeometry
import LuceCycles.TwoPaths.ExceptionalEvents.Schedule

namespace LuceCycles.TwoPaths

private theorem singleton_supply_at_query {n : ℕ} (consistent : ScheduleConsistency)
    {W : WindowData n} {s₁ : ℕ} {K d p₀ : ℝ} {tx : DeadlineSample n}
    (hR : 2 ≤ W.R) (hW : WindowRange W s₁) (hw : 0 < W.w)
    (hWR : W.R = windowR K d) (hWw : W.w = width d) (hp : W.p₀ ≤ p₀)
    (hb : W.b = deadlinesFrom (deadlineObservation tx))
    (hrows : W.rows = allottedPart (windowPart W.arr) (rankMap tx.1))
    (hσ : rankMap tx.1 ∈ fibre W) (hd : WindowDisplacement W (rankMap tx.1))
    (hsupply : SingletonSupply W.arr K d p₀ tx) (t : Fin (windowQueries W).length) :
    MarkedTestsPass W (windowState W (rankMap tx.1) t.val) ((windowQueries W).get t) := by
  let q := (windowQueries W).get t
  let G := windowState W (rankMap tx.1) t.val
  have hqmem : q ∈ windowQueries W := List.get_mem _ t
  have hr := window_query_supply_range hW hqmem
  have hs := hsupply q.1 (by rwa [← hWR])
  have hstate := (consistent W s₁ (rankMap tx.1) (by omega) hW hσ).2.2 t
  dsimp only at hstate
  change MarkedTestsPass W G q
  cases hq : q.2 with
  | none =>
    change (match q.2 with | none => _ | some _ => _) at hstate
    rw [hq] at hstate
    obtain ⟨hG, _, _, _, _⟩ := hstate
    have he : graphAtCut W.arr (index q.1) tx = G := by
      rw [graphAtCut_eq_cutGraph, ← hb, ← hG]
    have hcount : CandidateCount W.w (candidates W G q).ncard := by
      simpa only [← hWw, ← hb, ← hrows, he, candidates, hq] using hs.1
    have hsingle : p₀ * W.w ≤ ((singletonAnswers W G q).ncard : ℝ) := by
      simpa only [← hWw, ← hb, ← hrows, he, singletonAnswers, candidates, hq] using hs.2.1
    refine ⟨hcount, (mul_le_mul_of_nonneg_right hp hw.le).trans hsingle, ?_⟩
    change MarkedHeadsAllotted W (windowState W (rankMap tx.1) t.val)
    rw [hG]
    exact marked_allotted_at_cut hR hW hσ hd hr
  | some i =>
    change (match q.2 with | none => _ | some _ => _) at hstate
    rw [hq] at hstate
    obtain ⟨ha, hG, hi, hbi, _, _, _⟩ := hstate
    have he : graphAtSecondary q.1 i tx = G := by
      rw [graphAtSecondary_eq_secondaryGraph, ← hb, ← hG]
    have hs' := hs.2.2 ha i (by rwa [← hrows]) (by rwa [← hb])
    have hcount : CandidateCount W.w (candidates W G q).ncard := by
      simpa only [← hWw, ← ha, he, candidates, hq] using hs'.1
    have hsingle : p₀ * W.w ≤ ((singletonAnswers W G q).ncard : ℝ) := by
      simpa only [← hWw, ← ha, ← hb, ← hrows, he, singletonAnswers, candidates, hq,
        and_left_comm] using hs'.2
    refine ⟨hcount, (mul_le_mul_of_nonneg_right hp hw.le).trans hsingle, ?_⟩
    change MarkedHeadsAllotted W (windowState W (rankMap tx.1) t.val)
    rw [hG]
    exact marked_allotted_at_secondary hR hW hσ hd hr

private theorem no_failure_of_tests {n : ℕ} {W : WindowData n} {σ : Equiv.Perm (Fin n)}
    (hinit : InitialSingleton W (startGraph W σ)) (hsched : SchedulePass W)
    (hin : incomingTest W σ (startGraph W σ) (windowQueries W))
    (hguard : ∀ t : Fin (windowQueries W).length, MarkedTestsPass W (windowState W σ t.val)
      ((windowQueries W).get t))
    (hfinal : MarkedHeadsAllotted W (windowState W σ (windowQueries W).length)) :
    σ ∉ WindowFail W := by
  classical
  let qs := windowQueries W
  let G := startGraph W σ
  have hbefore (t : ℕ) (ht : t ≤ qs.length) : stopBefore W σ G qs t = none := by
    have hi : incomingTest W σ G qs := hin
    have hcheckpoint : ¬ (t = cutDepth qs (W.s₂ - W.R) ∧ ¬ incomingTest W σ G qs) :=
      fun h => h.2 hi
    unfold stopBefore
    rw [if_neg hcheckpoint]
    by_cases h : t < qs.length
    · rw [dif_pos h]
      have hg : guardTest W σ G qs ⟨t, h⟩ := hguard ⟨t, h⟩
      exact if_pos hg
    · rw [dif_neg h]
      have he : t = qs.length := by omega
      subst t
      exact if_pos hfinal
  have hsafe (t : ℕ) (ht : t ≤ qs.length) (stop : StopPosition × StopKind)
      (he : stopAtDepth W σ G qs t = some stop) :
      stop.2 ≠ .failure ∧ stop.2 ≠ .badSingleton := by
    cases t with
    | zero =>
      simp only [stopAtDepth, hbefore 0 ht] at he
      have hinit' : InitialSingleton W G := hinit
      by_cases hc : ClosedComponent G W.mark₁ <;> by_cases hs : SwitchReady W G <;>
        simp [initialStop, hinit', hsched, hc, hs] at he <;> simp [← he]
    | succ t =>
      simp only [stopAtDepth, hbefore (t + 1) ht] at he
      by_cases hm : mergerTest W σ G qs t <;> by_cases hc : closureTest W σ G qs t <;>
        by_cases hs : switchTest W σ G qs t <;>
        simp [stopAfter, hm, hc, hs] at he <;> simp [← he]
  change ¬ ((firstStop W σ).2 = .failure ∨ (firstStop W σ).2 = .badSingleton)
  unfold firstStop
  let result := (List.range (qs.length + 1)).findSome? (stopAtDepth W σ G qs)
  change ¬ ((result.getD (.atCut qs.length, .endOfWindow)).2 = .failure ∨
    (result.getD (.atCut qs.length, .endOfWindow)).2 = .badSingleton)
  cases he : result with
  | none => simp
  | some stop =>
    obtain ⟨t, ht, hstop⟩ := List.exists_of_findSome?_eq_some he
    have ht' := List.mem_range.mp ht
    have h := hsafe t (by omega) stop hstop
    exact not_or.mpr h

/-- Lemma 10.6, Steps 1 and 2. The simultaneous good event excludes the observable failures. -/
theorem good_excludes_first_failure : ScheduleConsistency → TestsPassOfGood := by
  intro consistent n W s₁ A₂ B₁ K d p₀ tx hR hslope hW hWR hWw hp hb hrows hadm hg
  have hw : 0 < W.w := hWw.symm ▸ inv_pos.mpr hslope.1
  have hσ : rankMap tx.1 ∈ fibre W := by
    refine ⟨?_, hadm, hrows.symm⟩
    intro i j he
    cases he
  have hd := window_displacement_of_good hWR hb hg
  have hguard := singleton_supply_at_query consistent hR hW hw hWR hWw hp hb hrows hσ hd
    hg.2.2.2.2.2
  have hsched : SchedulePass W := secondary_schedule_pass W s₁ (rankMap tx.1)
    (by omega) hw hW hσ (fun t _ => (hguard t).1)
  have hstates := consistent W s₁ (rankMap tx.1) (by omega) hW hσ
  have hin : incomingTest W (rankMap tx.1) (startGraph W (rankMap tx.1)) (windowQueries W) := by
    change BothIncoming W (windowState W (rankMap tx.1)
      (cutDepth (windowQueries W) (W.s₂ - W.R)))
    rw [hstates.1 (W.s₂ - W.R) (by omega) (by omega)]
    exact both_incoming_of_displacement hR hW hd
  have hfinal : MarkedHeadsAllotted W (windowState W (rankMap tx.1) (windowQueries W).length) := by
    rw [hstates.2.1]
    exact marked_allotted_at_cut hR hW hσ hd (window_cut_range hW (le_refl _) (by omega))
  exact no_failure_of_tests (initial_singleton_of_displacement hR hW hσ hd) hsched hin hguard hfinal

end LuceCycles.TwoPaths
