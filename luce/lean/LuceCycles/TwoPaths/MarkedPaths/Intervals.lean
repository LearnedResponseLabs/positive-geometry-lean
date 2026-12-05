-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Geometry

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ}

theorem live_before_tests {t : ℕ} (ht : t ≤ (windowQueries W).length)
    (hlive : σ ∈ SurvivesThrough W t) :
    stopBefore W σ (startGraph W σ) (windowQueries W) t = none := by
  have h := survives_local ht hlive
  cases t with
  | zero =>
    cases e : initialStop W (startGraph W σ) <;> simp_all [stopAtDepth]
  | succ t =>
    cases e : stopAfter W σ (startGraph W σ) (windowQueries W) t <;> simp_all [stopAtDepth]

theorem live_guards (t : Fin (windowQueries W).length)
    (hlive : σ ∈ SurvivesThrough W t.val) :
    MarkedTestsPass W (windowState W σ t.val) ((windowQueries W).get t) := by
  classical
  have h := live_before_tests t.isLt.le hlive
  unfold stopBefore at h
  split at h
  · contradiction
  · simp only [dif_pos t.isLt] at h
    split at h
    · assumption
    · contradiction

theorem open_mark_head {t : ℕ} (hr : WindowRange W s₁)
    (ht : t ≤ (windowQueries W).length) (hs : σ ∈ SurvivesThrough W t) {v : Fin n}
    (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n))) :
    ∃ h, openHead (windowState W σ t) v = some h := by
  have open_marks := (live_paths (range_marks_distinct hr) ht hs).2.1
  have hmark : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
  apply heads_of_open state_completion
  rcases hmark with rfl | rfl
  · exact fun h => open_marks (Or.inl h)
  · exact fun h => open_marks (Or.inr h)

theorem row_part (hf : σ ∈ fibre W) (i : Fin n) :
    W.rows i = windowPart W.arr (σ i) :=
  (congrFun hf.2.2 i).symm

theorem free_primary_rank_at_cut {j : ℕ} {r : Fin n} (hp : windowPart W.arr r = 0)
    (hf : FreeSlot (cutGraph W.arr j W.b σ) r) : index r ≤ j := by
  by_contra! hj
  exact hf (σ.symm r) (revealed_edge_iff.mpr ⟨σ.apply_symm_apply r, Or.inl ⟨hp, hj⟩⟩)

theorem free_secondary_row_at_cut {j : ℕ} {i : Fin n} (ha : W.arr = .fastLast)
    (hf : σ ∈ fibre W) (hp : W.rows i = 1)
    (hfree : FreeLabel (cutGraph W.arr j W.b σ) i) : n - j < W.b i := by
  by_contra! hb
  have hpart := (row_part hf i).symm.trans hp
  have he : (cutGraph W.arr j W.b σ).edge i = some (σ i) :=
    revealed_edge_iff.mpr ⟨rfl, Or.inr ⟨ha, hpart, hb⟩⟩
  rw [hfree] at he
  cases he

theorem retain_answer {heads : List (Fin n)} {start finish : ℕ}
    (hretain : σ ∈ intervalRetained W heads start finish)
    (t : Fin (windowQueries W).length) (hstart : start ≤ t.val) (hfinish : t.val < finish)
    (hlive : σ ∈ SurvivesThrough W t.val) :
    AllowedAnswer W heads (windowState W σ t.val) ((windowQueries W).get t)
      (answer σ ((windowQueries W).get t)) := by
  obtain ⟨_, ha⟩ := (hretain t.val hstart hfinish).resolve_left (fun h => h hlive)
  exact ha

theorem allowed_primary_row {heads : List (Fin n)} {G : PartialGraph n} {q : WindowQuery n}
    (hq : q.2 = none) (ha : AllowedAnswer W heads G q (answer σ q))
    {v h : Fin n} (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)))
    (hh : openHead G v = some h) : queryRow σ q ≠ h := by
  have avoid : AvoidsHeads W G (answer σ q) := by simpa [AllowedAnswer, hq] using ha
  have hmark : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
  intro e
  have e' : answer σ q = h := by simpa [queryRow, hq] using e
  rw [e'] at avoid
  rcases hmark with rfl | rfl
  · exact avoid.1 hh
  · exact avoid.2 hh

theorem fixed_head_step (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length)
    {v h : Fin n} (hh : openHead (windowState W σ t.val) v = some h)
    (hn : queryRow σ ((windowQueries W).get t) ≠ h) :
    openHead (windowState W σ (t.val + 1)) v = some h := by
  obtain ⟨hi, _⟩ := query_free_ends sc hR hr hf t
  rw [query_as_edge t]
  exact head_eq_of_reaches (step_label_free (query_row_image _) hi (head_spec hh).1 hn)
    (reaches_mono (extendGraph_extends _) (head_spec hh).2)

theorem fixed_head_interval (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) {start finish : ℕ} {v h : Fin n}
    (hle : start ≤ finish) (hfin : finish ≤ (windowQueries W).length)
    (hh : openHead (windowState W σ start) v = some h)
    (havoid : ∀ t : Fin (windowQueries W).length, start ≤ t.val → t.val < finish →
      openHead (windowState W σ t.val) v = some h → queryRow σ ((windowQueries W).get t) ≠ h) :
    openHead (windowState W σ finish) v = some h := by
  induction finish, hle using Nat.le_induction with
  | base => exact hh
  | succ t hstart ih =>
    have hlt : t < (windowQueries W).length := Nat.lt_of_succ_le hfin
    have hhead := ih hlt.le (fun u hs hu => havoid u hs (Nat.lt_succ_of_lt hu))
    exact fixed_head_step sc hR hr hf ⟨t, hlt⟩ hhead
      (havoid ⟨t, hlt⟩ hstart (Nat.lt_succ_self t) hhead)

theorem primary_fixed_in_retained (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) {heads : List (Fin n)} {root start finish : ℕ}
    (hre : σ ∈ intervalRetained W heads root finish)
    (hroot : root ≤ start) (hle : start ≤ finish) (hfin : finish ≤ (windowQueries W).length)
    (hs : σ ∈ SurvivesThrough W (finish - 1))
    {v h : Fin n} (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)))
    (hh : openHead (windowState W σ start) v = some h) (hp : W.rows h = 0) :
    openHead (windowState W σ finish) v = some h := by
  apply fixed_head_interval sc hR hr hf hle hfin hh
  intro t hstart ht hhead
  have live := survives_mono (show t.val ≤ finish - 1 by omega) hs
  have allow := retain_answer hre t (hroot.trans hstart) ht live
  cases hq : ((windowQueries W).get t).2 with
  | none => exact allowed_primary_row hq allow hv hhead
  | some i =>
    have hp' := (mem_window_queries.mp (List.get_mem _ _ :
      (windowQueries W).get t ∈ windowQueries W)).2.2
    rw [hq] at hp'
    have hi : W.rows i = 1 := hp'.2.1
    intro e
    have e' : i = h := by unfold queryRow at e; rw [hq] at e; exact e
    rw [e', hp] at hi
    cases hi

theorem switch_of_primary_heads {j : ℕ}
    (hcut : windowState W σ (cutDepth (windowQueries W) j) = cutGraph W.arr j W.b σ)
    (hheads : ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∃ h,
      openHead (windowState W σ (cutDepth (windowQueries W) j)) v = some h ∧
        W.rows h = 0 ∧ j ≤ W.b h) :
    SwitchReady W (windowState W σ (cutDepth (windowQueries W) j)) := by
  obtain ⟨h₁, h₁', hr₁, hb₁⟩ := hheads W.mark₁ (by simp)
  obtain ⟨h₂, h₂', hr₂, hb₂⟩ := hheads W.mark₂ (by simp)
  exact ⟨h₁, h₂, (head_spec h₁').2, (head_spec h₁').1,
    (head_spec h₂').2, (head_spec h₂').1, hr₁.trans hr₂.symm, fun r hpart hf =>
      let hj := free_primary_rank_at_cut (hpart.trans hr₁) (hcut ▸ hf)
      ⟨hj.trans hb₁, hj.trans hb₂⟩⟩

/-- The endpoint tests include the answer that exhausts the interval (9.8c, 3494–3502). -/
theorem fast_first_interval_ends (sc : ScheduleConsistency) : EndingSwitchFastFirst := by
  intro n W s₁ j σ ha hR hr hf hj hgood qs start finish hs hretain
  have hj' : j ∈ startCuts (W.s₂ - W.R) W.N (primaryLength W.w) := by
    simpa [intervalLength, secondaryLength, ha] using hj
  obtain ⟨_, hlo, hhi, _⟩ := start_cut_bounds hr hj'
  have hlt : start < finish := interval_has_answer hr hj'
  have hle : finish ≤ qs.length := cut_depth_le_length _ _
  have hcut := (sc W s₁ σ hR hr hf).1 (j - primaryLength W.w) hlo (by omega)
  have hands (hprev : σ ∈ SurvivesThrough W (finish - 1)) :
      SwitchReady W (windowState W σ finish) := by
    apply switch_of_primary_heads hcut
    intro v hv
    obtain ⟨h, hh⟩ := open_mark_head hr (cut_depth_le_length qs j) hs hv
    have geo := (window_mark_geometry sc W s₁ σ hR hr hf
      (survives_mono (cut_depth_antitone hhi) hs)).1 v hv j (by omega) hhi
    obtain ⟨a, ha', hgt⟩ := geo.2 h hh
    have e : index h = a := by simpa [windowCoordinate, ha] using ha'
    have hp : W.rows h = 0 := by simp [row_part hf, windowPart, ha]
    refine ⟨h, primary_fixed_in_retained sc hR hr hf hretain le_rfl hlt.le hle hprev hv hh hp,
      hp, hgood h (Or.inl ha) ?_⟩
    simpa [nominalRank, ha, e] using hgt
  refine ⟨?_, hands⟩
  intro hend
  exact (live_paths (range_marks_distinct hr) hle hend).2.2
    (hands (survives_mono (Nat.sub_le _ _) hend))

end LuceCycles.TwoPaths.MarkedPaths
