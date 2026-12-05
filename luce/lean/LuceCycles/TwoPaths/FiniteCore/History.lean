-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.Answers

open Equiv MeasureTheory ProbabilityTheory Set
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ π : Perm (Fin n)}

/-- The first observation is the graph at the starting cut. Observation length
  `t + 1` includes that graph and the graphs through answer depth `t`. -/
noncomputable def windowObservation (W : WindowData n) (t : ℕ) (σ : Perm (Fin n)) :
    Prop × PartialGraph n :=
  (σ ∈ fibre W, windowState W σ (min t (windowQueries W).length))

theorem observation_fibre_iff {t : ℕ}
    (h : π ∈ prefixNode (windowObservation W) (t + 1) σ) :
    π ∈ fibre W ↔ σ ∈ fibre W :=
  iff_of_eq (congrArg Prod.fst (h 0 (Nat.zero_lt_succ _)))

theorem observation_graph_eq {t u : ℕ} (hu : u ≤ t) (hb : u ≤ (windowQueries W).length)
    (h : π ∈ prefixNode (windowObservation W) (t + 1) σ) :
    windowState W π u = windowState W σ u := by
  simpa only [windowObservation, min_eq_left hb] using
    congrArg Prod.snd (h u (Nat.lt_succ_of_le hu))

theorem observed_prefix_eq (hf : σ ∈ fibre W) {t : ℕ} (ht : t ≤ (windowQueries W).length) :
    prefixNode (windowObservation W) (t + 1) σ =
      fibre W ∩ graphNode W t (windowState W σ t) := by
  ext π
  constructor
  · intro h
    exact ⟨(observation_fibre_iff h).mpr hf, observation_graph_eq le_rfl ht h⟩
  · rintro ⟨hp, hg⟩ u hu
    have hstate := Exposure.window_state_completes hp t
    rw [show windowState W π t = windowState W σ t from hg] at hstate
    exact Prod.ext (propext ⟨fun _ => hf, fun _ => hp⟩)
      ((Exposure.earlier_graph_eq hf hp (by omega) hstate).symm)

theorem observed_prefix_mass (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    {t : ℕ} (ht : t ≤ (windowQueries W).length) (E : Set (Perm (Fin n))) :
    let node := prefixNode (windowObservation W) (t + 1) σ
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows (windowState W σ t))
    chance (fibreLaw W) (node ∩ E) = chance (fibreLaw W) node * chance ν E := by
  intro node ν
  have hsupport := uniform_supported (fibre W)
  have hnode := window_node_law W s₁ t σ hR hr ht hf
  let G := graphNode W t (windowState W σ t)
  have eq (A : Set (Perm (Fin n))) :
      chance (fibreLaw W) (node ∩ A) = chance (fibreLaw W) (G ∩ A) := by
    apply chance_eq_on_support hsupport
    intro π hπ
    rw [show node = fibre W ∩ G from observed_prefix_eq hf ht]
    simp [hπ]
  have eq' : chance (fibreLaw W) node = chance (fibreLaw W) G := by
    simpa using eq univ
  rw [eq E, eq']
  exact hnode.2 E

theorem stop_depth_le (W : WindowData n) (σ : Perm (Fin n)) :
    (firstStop W σ).1.depth ≤ (windowQueries W).length :=
  (first_stop_scan W σ).elim (fun h => h.2.1.le) (fun h => h.2.1)

theorem survives_at_last (W : WindowData n) :
    SurvivesThrough W (windowQueries W).length = Survives W := by
  ext σ
  exact ⟨fun h => h.resolve_right (Nat.not_lt.mpr (stop_depth_le W σ)), Or.inl⟩

theorem entered_of_survives {t : ℕ} (ht : t < (windowQueries W).length)
    (hs : σ ∈ SurvivesThrough W t) : EnteredQuery W σ t := by
  refine ⟨ht, hs.elim (fun h => ?_) id⟩
  rcases first_stop_scan W σ with ⟨_, he, _⟩ | ⟨hn, _⟩
  · rwa [he]
  · exact (hn h).elim

noncomputable def testedSurvival (W : WindowData n) : ℕ → Set (Perm (Fin n))
  | 0 => univ
  | t + 1 => fibre W ∩ SurvivesThrough W (min t (windowQueries W).length)

theorem tested_survival_antitone (W : WindowData n) : Antitone (testedSurvival W) := by
  intro t u h
  cases t with
  | zero => exact subset_univ _
  | succ t =>
    cases u with
    | zero => omega
    | succ u =>
      exact fun _ hp => ⟨hp.1, survives_mono (min_le_min_right _ (Nat.le_of_succ_le_succ h)) hp.2⟩

theorem tested_survival_observable (hR : 0 < W.R) (hr : WindowRange W s₁) (t : ℕ) :
    PrefixObservable (windowObservation W) t (testedSurvival W t) := by
  cases t with
  | zero => intro _ _ _; simp [testedSurvival]
  | succ t =>
    intro σ π h
    have hh := observation_fibre_iff h
    have hb : min t (windowQueries W).length ≤ (windowQueries W).length := min_le_right _ _
    have hg := observation_graph_eq (min_le_left t _) hb h
    constructor
    · intro hp
      have hf := hh.mp hp.1
      exact ⟨hf, (window_tests_observable W s₁ _ σ π hR hr hb hf hp.1 hg.symm).1.mpr hp.2⟩
    · intro hf
      have hp := hh.mpr hf.1
      exact ⟨hp, (window_tests_observable W s₁ _ σ π hR hr hb hf.1 hp hg.symm).1.mp hf.2⟩

theorem answer_eq_of_graph_eq (t : Fin (windowQueries W).length)
    (he : windowState W σ (t.val + 1) = windowState W π (t.val + 1)) :
    answer σ ((windowQueries W).get t) = answer π ((windowQueries W).get t) := by
  let q := (windowQueries W).get t
  have edge : (windowState W σ (t.val + 1)).edge (queryRow σ q) = some (queryRank σ q) := by
    rw [query_as_edge t]
    apply extendGraph_edge.mpr
    by_cases h : FreeLabel (windowState W σ t.val) (queryRow σ q)
    · exact Or.inr ⟨h, rfl, query_row_image q⟩
    · left
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp h
      have hc := (state_completion (W := W) (σ := σ)) _ _ hr
      rwa [← query_row_image q, hc]
  have hc := (state_completion (W := W) (σ := π)) _ _ (he ▸ edge)
  change answer σ q = answer π q
  cases hq : q.2 with
  | none =>
    have hc' : π (σ.symm q.1) = q.1 := by simpa [queryRow, queryRank, answer, hq] using hc
    simpa only [Equiv.symm_apply_apply, answer, hq] using congrArg π.symm hc'
  | some i =>
    simpa [queryRow, queryRank, answer, hq] using hc.symm

end LuceCycles.TwoPaths.FiniteCoreProof
