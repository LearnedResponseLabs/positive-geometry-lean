-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.History

open Equiv MeasureTheory ProbabilityTheory Set
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ : Perm (Fin n)}

private theorem before_test_failure {G : PartialGraph n} {qs : List (WindowQuery n)} {t : ℕ}
    {p : StopPosition × StopKind} (h : stopBefore W σ G qs t = some p) : p.2 = .failure := by
  classical
  unfold stopBefore at h
  split at h
  · cases h
    rfl
  · split at h <;> split at h <;> cases h <;> rfl

theorem tested_stop_cases (hs : σ ∉ Survives W) :
    (firstStop W σ).1 = .initial ∧ initialStop W (startGraph W σ) = some (firstStop W σ).2 ∨
    (∃ t : Fin (windowQueries W).length, (firstStop W σ).1 = .afterQuery t.val ∧
      stopAfter W σ (startGraph W σ) (windowQueries W) t.val = some (firstStop W σ).2) ∨
    (firstStop W σ).2 = .failure := by
  obtain ⟨_, hbound, htest, _⟩ :=
    (first_stop_scan W σ).resolve_left (fun h => hs h.1)
  cases e : (firstStop W σ).1.depth with
  | zero =>
    rw [e] at htest
    cases hi : initialStop W (startGraph W σ) with
    | none =>
      exact Or.inr (Or.inr (before_test_failure (by simpa [stopAtDepth, hi] using htest)))
    | some k =>
      have hp : (.initial, k) = firstStop W σ := by simpa [stopAtDepth, hi] using htest
      exact Or.inl ⟨(congrArg Prod.fst hp).symm, congrArg some (congrArg Prod.snd hp)⟩
  | succ t =>
    rw [e] at htest hbound
    cases ha : stopAfter W σ (startGraph W σ) (windowQueries W) t with
    | none =>
      exact Or.inr (Or.inr (before_test_failure (by simpa [stopAtDepth, ha] using htest)))
    | some k =>
      have hp : (.afterQuery t, k) = firstStop W σ := by simpa [stopAtDepth, ha] using htest
      exact Or.inr (Or.inl ⟨⟨t, hbound⟩, (congrArg Prod.fst hp).symm,
        ha.trans (congrArg some (congrArg Prod.snd hp))⟩)

private theorem initial_stop_facts {G : PartialGraph n} {k : StopKind}
    (h : initialStop W G = some k) :
    k = .badSingleton ∨
    (k = .initiallyClosed ∧ InitialSingleton W G ∧ ClosedComponent G W.mark₁) ∨
    k = .failure ∨
    (k = .switch ∧ InitialSingleton W G ∧ ¬ ClosedComponent G W.mark₁ ∧
      SchedulePass W ∧ SwitchReady W G) := by
  classical
  unfold initialStop at h
  split at h
  · cases h
    exact Or.inl rfl
  · rename_i hs
    split at h
    · rename_i hc
      cases h
      exact Or.inr (Or.inl ⟨rfl, not_not.mp hs, hc⟩)
    · rename_i hc
      split at h
      · cases h
        exact Or.inr (Or.inr (Or.inl rfl))
      · rename_i hp
        split at h
        · rename_i hsw
          cases h
          exact Or.inr (Or.inr (Or.inr ⟨rfl, not_not.mp hs, hc, not_not.mp hp, hsw⟩))
        · cases h

private theorem answer_stop_facts {t : ℕ} {k : StopKind}
    (h : stopAfter W σ (startGraph W σ) (windowQueries W) t = some k) :
    k = .merger ∨
    (k = .closure ∧ ¬ SameComponent (windowState W σ (t + 1)) W.mark₁ W.mark₂ ∧
      (ClosedComponent (windowState W σ (t + 1)) W.mark₁ ∨
       ClosedComponent (windowState W σ (t + 1)) W.mark₂)) ∨
    (k = .switch ∧ ¬ SameComponent (windowState W σ (t + 1)) W.mark₁ W.mark₂ ∧
      SwitchReady W (windowState W σ (t + 1))) := by
  classical
  unfold stopAfter at h
  split at h
  · cases h
    exact Or.inl rfl
  · rename_i hm
    split at h
    · rename_i hc
      cases h
      exact Or.inr (Or.inl ⟨rfl, hm, hc⟩)
    · split at h
      · rename_i hs
        cases h
        exact Or.inr (Or.inr ⟨rfl, hm, hs⟩)
      · cases h

theorem merger_entered (h : σ ∈ MergerStop W) :
    ∃ t : Fin (windowQueries W).length,
      EnteredQuery W σ t.val ∧ firstStop W σ = (.afterQuery t.val, .merger) := by
  have hk : (firstStop W σ).2 = .merger := h
  have hn : σ ∉ Survives W := by simp [Survives, hk]
  rcases tested_stop_cases hn with ⟨_, hi⟩ | ⟨t, ht, _⟩ | he
  · simpa [hk] using initial_stop_facts hi
  · exact ⟨t, ⟨t.isLt, by rw [ht]; exact Nat.lt_succ_self _⟩, Prod.ext ht hk⟩
  · rw [hk] at he
    cases he

private theorem switch_first_stop (hr : WindowRange W s₁) (h : σ ∈ SwitchStop W) :
    let t := (firstStop W σ).1.depth
    σ ∉ ClosedAtStart W ∧ ¬ SameComponent (windowState W σ t) W.mark₁ W.mark₂ ∧
      SwitchReady W (windowState W σ t) := by
  have hk : (firstStop W σ).2 = .switch := h
  have hn : σ ∉ Survives W := by simp [Survives, hk]
  dsimp only
  rcases tested_stop_cases hn with ⟨ht, hi⟩ | ⟨t, ht, ha⟩ | he
  · obtain ⟨hs, hc, _, hsw⟩ : InitialSingleton W (startGraph W σ) ∧
        ¬ ClosedComponent (startGraph W σ) W.mark₁ ∧
        SchedulePass W ∧ SwitchReady W (startGraph W σ) := by
      simpa [hk] using initial_stop_facts hi
    rw [ht]
    exact ⟨hc, fun p => range_marks_distinct hr (singleton_component_eq hs p), hsw⟩
  · obtain ⟨hm, hs⟩ : ¬ SameComponent (windowState W σ (t.val + 1)) W.mark₁ W.mark₂ ∧
        SwitchReady W (windowState W σ (t.val + 1)) := by
      simpa [hk] using answer_stop_facts ha
    have hsurv : σ ∈ SurvivesThrough W 0 := Or.inr (by rw [ht]; exact Nat.zero_lt_succ _)
    have hc := (live_paths (range_marks_distinct hr) (Nat.zero_le _) hsurv).2.1
    rw [ht]
    exact ⟨fun h => hc (Or.inl h), hm, hs⟩
  · rw [hk] at he
    cases he

private theorem separated_at_stop (h : (firstStop W σ).2 = .initiallyClosed ∨
    (firstStop W σ).2 = .closure) : ¬ σ.SameCycle W.mark₁ W.mark₂ := by
  have hn : σ ∉ Survives W := by
    rcases h with hk | hk <;> simp [Survives, hk]
  rcases tested_stop_cases hn with ⟨_, hi⟩ | ⟨t, _, ha⟩ | he
  · obtain ⟨hs, hc⟩ : InitialSingleton W (startGraph W σ) ∧
        ClosedComponent (startGraph W σ) W.mark₁ := by
      rcases h with hk | hk <;> simpa [hk] using initial_stop_facts hi
    exact not_same_cycle_of_closed_singleton _ σ _ _ (state_completion (W := W) (t := 0)) hc hs
  · obtain ⟨hm, hc⟩ : ¬ SameComponent (windowState W σ (t.val + 1)) W.mark₁ W.mark₂ ∧
        (ClosedComponent (windowState W σ (t.val + 1)) W.mark₁ ∨
         ClosedComponent (windowState W σ (t.val + 1)) W.mark₂) := by
      rcases h with hk | hk <;> simpa [hk] using answer_stop_facts ha
    exact closure_before_merger _ σ _ _ state_completion hm hc
  · rw [he] at h
    simp at h

/-- The distinct first-switch nodes contribute half their mass in Step 2
  (9.8c, 3369–3386). -/
theorem first_stop_mass (hR : 0 < W.R) (hr : WindowRange W s₁) (hF : (fibre W).Nonempty) :
    chance (fibreLaw W) {σ | σ.SameCycle W.mark₁ W.mark₂} ≤
      (1 / 2 : ℝ) * (1 - chance (fibreLaw W) (ClosedAtStart W)) +
        chance (fibreLaw W) (WindowFail W) + chance (fibreLaw W) (MergerStop W) +
        chance (fibreLaw W) (Survives W) := by
  classical
  let μ := fibreLaw W
  let same : Set (Perm (Fin n)) := {σ | σ.SameCycle W.mark₁ W.mark₂}
  let ι := Fin ((windowQueries W).length + 1) × PartialGraph n
  let sw (I : ι) : Set (Perm (Fin n)) := {σ | σ ∈ fibre W ∧
      windowState W σ I.1.val = I.2 ∧ σ ∈ SwitchStop W ∧ (firstStop W σ).1.depth = I.1.val}
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn (Set.toFinite _) hF
  have hdis : Pairwise (fun I J => Disjoint (sw I) (sw J)) := by
    intro I J hne
    refine disjoint_left.mpr fun σ hI hJ => hne ?_
    have ht := hI.2.2.2.symm.trans hJ.2.2.2
    exact Prod.ext (Fin.ext ht) (hI.2.1.symm.trans (by rw [ht]; exact hJ.2.1))
  have hhalf (I : ι) : sw I ⊆ (ClosedAtStart W)ᶜ ∧
      chance μ (sw I ∩ (fibre W ∩ same)) = (1 / 2 : ℝ) * chance μ (sw I) := by
    refine ⟨fun σ hσ => (switch_first_stop hr hσ.2.2.1).1, ?_⟩
    by_cases hsw : (sw I).Nonempty
    · obtain ⟨σ, hf, hG, hkind, hd⟩ := hsw
      have hle := Nat.le_of_lt_succ I.1.isLt
      let t := I.1.val
      let node := prefixNode (windowObservation W) (t + 1) σ
      have hnode : sw I = node := by
        rw [show node = fibre W ∩ graphNode W t (windowState W σ t) from observed_prefix_eq hf hle]
        ext π
        constructor
        · intro hπ
          exact ⟨hπ.1, hπ.2.1.trans hG.symm⟩
        · intro hπ
          have he : windowState W σ t = windowState W π t := hπ.2.symm
          have hs : σ ∉ SurvivesThrough W t := by
            change ¬ (σ ∈ Survives W ∨ t < (firstStop W σ).1.depth)
            have hk : (firstStop W σ).2 = .switch := hkind
            simp [Survives, hk, hd, t]
          have hstop := (window_tests_observable W s₁ t σ π hR hr hle hf hπ.1 he).2.2 hs
          have hk' : (firstStop W π).2 = .switch := by
            rw [← hstop]
            exact hkind
          have hd' : (firstStop W π).1.depth = t := by rw [← hstop]; exact hd
          exact ⟨hπ.1, he.symm.trans hG, hk', hd'⟩
      have hfact := (switch_first_stop hr hkind).2
      rw [hd] at hfact
      have hb := switch_half W (windowState W σ t) (node_completions_nonempty hf t) hfact.1 hfact.2
      have hinter : node ∩ (fibre W ∩ same) = node ∩ same := by
        ext π
        exact ⟨fun hp => ⟨hp.1, hp.2.2⟩, fun hp => ⟨hp.1, (observation_fibre_iff hp.1).mpr hf, hp.2⟩⟩
      rw [hnode, hinter, observed_prefix_mass hR hr hf hle, hb, mul_comm]
    · simp [not_nonempty_iff_eq_empty.mp hsw, chance]
  have hcover : fibre W ∩ same ⊆ WindowFail W ∪ MergerStop W ∪ Survives W ∪ ⋃ I, sw I := by
    rintro σ ⟨hf, hc⟩
    have ht := stop_depth_le W σ
    cases hk : (firstStop W σ).2 with
    | badSingleton => exact Or.inl (Or.inl (Or.inl (Or.inr hk)))
    | initiallyClosed => exact (separated_at_stop (Or.inl hk) hc).elim
    | failure => exact Or.inl (Or.inl (Or.inl (Or.inl hk)))
    | merger => exact Or.inl (Or.inl (Or.inr hk))
    | closure => exact (separated_at_stop (Or.inr hk) hc).elim
    | switch => exact Or.inr (mem_iUnion.mpr ⟨⟨⟨_, Nat.lt_succ_of_le ht⟩, windowState W σ _⟩, hf, rfl, hk, rfl⟩)
    | endOfWindow => exact Or.inl (Or.inr hk)
  have h := first_stop_partition (Perm (Fin n)) ι μ (fibre W ∩ same) (ClosedAtStart W)
    (WindowFail W) (MergerStop W) (Survives W) sw hdis hhalf hcover
  have he : chance μ (same ∩ fibre W) = chance μ same :=
    chance_inter_support (uniform_supported (fibre W)) same
  rw [inter_comm (fibre W) same, he] at h
  exact h

end LuceCycles.TwoPaths.FiniteCoreProof
