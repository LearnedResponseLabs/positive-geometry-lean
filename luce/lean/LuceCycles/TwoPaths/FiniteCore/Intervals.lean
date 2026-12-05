-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.History
import LuceCycles.TwoPaths.FiniteCore.Products

open Equiv MeasureTheory ProbabilityTheory Set
open scoped BigOperators
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ π : Perm (Fin n)}

private def intervalAllowedAt (W : WindowData n) (heads : List (Fin n)) :
    ℕ → Set (Perm (Fin n))
  | 0 => ∅
  | t + 1 => {π | π ∈ fibre W ∧ ∃ h : t < (windowQueries W).length,
      let q := (windowQueries W).get ⟨t, h⟩
      AllowedAnswer W heads (windowState W π t) q (answer π q)}

private theorem interval_allowed_observable (W : WindowData n) (heads : List (Fin n)) (t : ℕ) :
    PrefixObservable (windowObservation W) (t + 1) (intervalAllowedAt W heads t) := by
  cases t with
  | zero => intro _ _ _; simp [intervalAllowedAt]
  | succ t =>
    intro σ π h
    have hF := observation_fibre_iff h
    change (_ ∧ (∃ _, _)) ↔ (_ ∧ (∃ _, _))
    refine and_congr hF (exists_congr fun ht => ?_)
    dsimp only
    rw [observation_graph_eq (Nat.le_succ _) ht.le h,
      answer_eq_of_graph_eq ⟨t, ht⟩ (observation_graph_eq le_rfl ht h)]

private theorem shifted_retention (hf : π ∈ fibre W) {heads : List (Fin n)} {start finish : ℕ}
    (hb : finish ≤ (windowQueries W).length) :
    π ∈ Retained (fun t => (testedSurvival W t)ᶜ) (intervalAllowedAt W heads)
      (start + 1) (finish + 1) ↔ π ∈ intervalRetained W heads start finish := by
  have step (t : ℕ) (ht : t < finish) :
      (π ∈ (testedSurvival W (t + 1))ᶜ ∨ π ∈ intervalAllowedAt W heads (t + 1)) ↔
      (π ∈ (SurvivesThrough W t)ᶜ ∨ ∃ h : t < (windowQueries W).length,
        AllowedAnswer W heads (windowState W π t) ((windowQueries W).get ⟨t, h⟩)
          (answer π ((windowQueries W).get ⟨t, h⟩))) := by
    simp [testedSurvival, intervalAllowedAt, hf, min_eq_left (ht.le.trans hb)]
  constructor
  · intro hh t ht htf
    exact (step t htf).mp (hh (t + 1) (by omega) (by omega))
  · intro hh t ht htf
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact (step u (by omega)).mpr (hh u (by omega) (by omega))

private theorem chance_pos_on_node (hf : σ ∈ fibre W) (t : ℕ) :
    0 < chance (fibreLaw W) (prefixNode (windowObservation W) (t + 1) σ) := by
  rw [fibreLaw, chance_uniform]
  have h : σ ∈ fibre W ∩ prefixNode (windowObservation W) (t + 1) σ :=
    ⟨hf, fun _ _ => rfl⟩
  have hn := (Set.ncard_pos (Set.toFinite _)).mpr (show (fibre W ∩ _).Nonempty from ⟨σ, h⟩)
  have hd := (Set.ncard_pos (Set.toFinite _)).mpr (show (fibre W).Nonempty from ⟨σ, hf⟩)
  positivity

theorem good_interval_mass : GoodIntervalConditional := by
  classical
  intro n W s₁ j σ hR hw hp hp₂ hr hf hj hg hu qs start finish hs G ν δ
  let heads := originalSecondaryHeads W G
  let μ := fibreLaw W
  let root := prefixNode (windowObservation W) (start + 1) σ
  let stopped := fun t => (testedSurvival W t)ᶜ
  let allowed := intervalAllowedAt W heads
  let a := fun t => slotFactor W heads j (t - 1)
  haveI : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨σ, hf⟩
  have hstart : start ≤ (windowQueries W).length := cut_depth_le_length _ _
  have hfinish : finish ≤ (windowQueries W).length := cut_depth_le_length _ _
  have hsf : start ≤ finish := (interval_has_answer hr hj).le
  have root_state {π : Perm (Fin n)} (hπ : π ∈ root) :
      π ∈ fibre W ∧ windowState W π start = G ∧ π ∈ SurvivesThrough W start := by
    have hfπ := (observation_fibre_iff hπ).mpr hf
    have he := observation_graph_eq le_rfl hstart hπ
    exact ⟨hfπ, he, (window_tests_observable W s₁ start σ π hR hr hstart hf hfπ he.symm).1.mp hs⟩
  have hlocal (u : ℕ) (hu₁ : start + 1 ≤ u) (hu₂ : u < finish + 1)
      (π : Perm (Fin n)) (hπ : π ∈ root ∩ Retained stopped allowed (start + 1) u)
      (hlive : π ∉ stopped u) :
      a u * chance μ (root ∩ prefixNode (windowObservation W) u π) ≤
        chance μ ((root ∩ prefixNode (windowObservation W) u π) ∩ allowed u) := by
    obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
    have hst : start ≤ t := by omega
    have htf : t < finish := by omega
    have ht : t < (windowQueries W).length := htf.trans_le hfinish
    obtain ⟨hfπ, heq, _⟩ := root_state hπ.1
    have hsurv : π ∈ SurvivesThrough W t := by
      simpa [stopped, testedSurvival, hfπ, min_eq_left ht.le] using hlive
    have hret := (shifted_retention hfπ ht.le).mp hπ.2
    have hb := interval_answer_mass W s₁ j σ π hR hw hp hp₂ hr hf hfπ hj hg hu hs heq
      ⟨t, ht⟩ hst htf (entered_of_survives ht hsurv) hret
    let node := prefixNode (windowObservation W) (t + 1) π
    let q := qs.get ⟨t, ht⟩
    let E : Set (Perm (Fin n)) := {π' | AllowedAnswer W heads (windowState W π t) q (answer π' q)}
    have sub : node ⊆ root := by
      intro π' hπ' v hv
      exact (hπ' v (lt_of_lt_of_le hv (Nat.succ_le_succ hst))).trans (hπ.1 v hv)
    have he : node ∩ allowed (t + 1) = node ∩ E := by
      ext π'
      constructor
      · rintro ⟨hn, _, h, ha⟩
        refine ⟨hn, ?_⟩
        rwa [observation_graph_eq le_rfl ht.le hn] at ha
      · rintro ⟨hn, ha⟩
        exact ⟨hn, (observation_fibre_iff hn).mpr hfπ, ht,
          (observation_graph_eq le_rfl ht.le hn).symm ▸ ha⟩
    change a (t + 1) * chance μ (root ∩ node) ≤ chance μ ((root ∩ node) ∩ allowed (t + 1))
    rw [inter_eq_right.mpr sub, he, observed_prefix_mass hR hr hfπ ht.le E, mul_comm (a _)]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    simpa only [a, Nat.add_sub_cancel, slotFactor, dif_pos ht] using hb
  have hend : root ∩ Retained stopped allowed (start + 1) (finish + 1) ⊆ stopped (finish + 1) := by
    intro π hπ
    obtain ⟨hfπ, heq, hsπ⟩ := root_state hπ.1
    have hret := (shifted_retention hfπ hfinish).mp hπ.2
    have hn : π ∉ SurvivesThrough W finish := by
      cases ha : W.arr with
      | fastFirst =>
        have he : heads = [] := by simp [heads, originalSecondaryHeads, ha]
        have hf' : finish = cutDepth qs (j - primaryLength W.w) := by
          simp [finish, intervalLength, secondaryLength, ha]
        exact hf'.symm ▸
          (ending_switch_fast_first_given schedule_consistency W s₁ j π ha hR hr hfπ hj hg hsπ
            (hf' ▸ he ▸ hret)).1
      | fastLast =>
        have hh : originalSecondaryHeads W (windowState W π start) = heads := congrArg _ heq
        exact (ending_switch_fast_last_given schedule_consistency W s₁ j π ha hR hr hfπ hj hg hu hsπ
          (hh.symm ▸ hret)).1
    simpa [stopped, testedSurvival, hfπ, min_eq_left hfinish] using hn
  have hproduct := padded_lower_bound (Perm (Fin n)) (Prop × PartialGraph n) μ
    (windowObservation W) root stopped allowed a (start + 1) (finish + 1) (by omega)
    (fun _ _ h => compl_subset_compl.mpr (tested_survival_antitone W h))
    (fun t σ π h => not_congr (tested_survival_observable hR hr t σ π h))
    (interval_allowed_observable W heads)
    (fun u hu₁ hu₂ => by
      have ht : u - 1 < (windowQueries W).length := by omega
      simpa only [a, slotFactor, dif_pos ht] using
        answer_factor_mem hw hp hp₂ heads j (secondaryLength W.arr W.w) (qs.get ⟨u - 1, ht⟩))
    hlocal hend
  have hδ : δ ≤ ∏ t ∈ Finset.Ico (start + 1) (finish + 1), a t := by
    rw [← Finset.prod_Ico_add' a start finish 1]
    simpa only [a, Nat.add_sub_cancel] using interval_product_le hR hw hp hp₂ hr hf hj G
  have he : root ∩ stopped (finish + 1) = root ∩ (SurvivesThrough W finish)ᶜ := by
    ext π
    have eq : ∀ h : π ∈ root, π ∈ stopped (finish + 1) ↔ π ∉ SurvivesThrough W finish := by
      intro h
      simp [stopped, testedSurvival, (root_state h).1, min_eq_left hfinish]
    exact ⟨fun h => ⟨h.1, (eq h.1).mp h.2⟩, fun h => ⟨h.1, (eq h.1).mpr h.2⟩⟩
  rw [he, observed_prefix_mass hR hr hf hstart] at hproduct
  have hm : 0 < chance μ root := chance_pos_on_node hf start
  have hstop : δ ≤ chance ν (SurvivesThrough W finish)ᶜ :=
    le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_right hδ hm.le).trans (by simpa only [mul_comm] using hproduct)) hm
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn (Set.toFinite _) (node_completions_nonempty hf start)
  change δ ≤ ν.real (SurvivesThrough W finish)ᶜ at hstop
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hstop
  change ν.real _ ≤ _
  linarith

theorem good_interval_chain_mass : GoodIntervalsChain := by
  classical
  intro n W s₁ hR hw hp hp₂ hr hF hu δ η hη hηδ
  let μ := fibreLaw W
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn (Set.toFinite _) hF
  let qs := windowQueries W
  let intervals := (goodIntervals W).map fun I => (I.1 + 1, I.2 + 1)
  have hM : 0 < primaryLength W.w := by
    have hw₁ : 1 < W.w := by linarith
    exact Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) (by linarith)) (Real.log_pos hw₁))
  have hlen : 0 < intervalLength W.arr W.w := Nat.lt_of_lt_of_le hM (Nat.le_add_right _ _)
  obtain ⟨hc, ho, he⟩ := good_intervals_order W s₁ hR hlen hr
  have hδ := interval_bound_mem hw hp hp₂
  have hη' : η ∈ Icc (0 : ℝ) 1 := ⟨hη, hηδ.trans hδ.2⟩
  have hpair : intervals.Pairwise (fun a b => a.2 ≤ b.1) := List.pairwise_map.mpr
    (ho.imp fun h => Nat.succ_le_succ h)
  have hends (I : ℕ × ℕ) (hI : I ∈ intervals) : I.1 ≤ I.2 ∧ I.2 ≤ qs.length + 1 := by
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hI
    exact ⟨Nat.succ_le_succ (he J hJ).1.le, Nat.succ_le_succ (he J hJ).2⟩
  have hlocal (I : ℕ × ℕ) (hI : I ∈ intervals) (σ : Perm (Fin n))
      (hσ : σ ∈ univ ∩ testedSurvival W I.1) :
      let node := univ ∩ prefixNode (windowObservation W) I.1 σ
      chance μ (node ∩ testedSurvival W I.2) ≤ (1 - η) * chance μ node := by
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hI
    have hfinish := (he J hJ).2
    have hstart := (he J hJ).1.le.trans hfinish
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hJ
    obtain ⟨hj, hg⟩ := List.mem_filter.mp hj
    have hg' := of_decide_eq_true hg
    let start := cutDepth qs j
    let finish := cutDepth qs (j - intervalLength W.arr W.w)
    change σ ∈ univ ∩ testedSurvival W (start + 1) at hσ
    have hf := hσ.2.1
    have hstart' : start ≤ (windowQueries W).length := hstart
    have hfinish' : finish ≤ (windowQueries W).length := hfinish
    have hs : σ ∈ SurvivesThrough W start := by
      simpa only [min_eq_left hstart'] using hσ.2.2
    have hb := good_interval_mass W s₁ j σ hR hw hp hp₂ hr hf hj hg' hu hs
    let node := prefixNode (windowObservation W) (start + 1) σ
    intro _
    change chance μ ((univ ∩ node) ∩ testedSurvival W (finish + 1)) ≤
      (1 - η) * chance μ (univ ∩ node)
    simp only [univ_inter]
    have hE : node ∩ testedSurvival W (finish + 1) = node ∩ SurvivesThrough W finish := by
      ext π
      constructor
      · rintro ⟨hn, _, ht⟩
        exact ⟨hn, by simpa only [min_eq_left hfinish'] using ht⟩
      · rintro ⟨hn, ht⟩
        exact ⟨hn, (observation_fibre_iff hn).mpr hf, by simpa only [min_eq_left hfinish'] using ht⟩
    rw [hE, observed_prefix_mass hR hr hf hstart]
    rw [mul_comm (1 - η)]
    exact mul_le_mul_of_nonneg_left (hb.trans (sub_le_sub_left hηδ 1)) measureReal_nonneg
  have bound := conditional_chain (Perm (Fin n)) (Prop × PartialGraph n) μ (windowObservation W)
    univ (testedSurvival W) intervals (qs.length + 1) η hη' (tested_survival_antitone W)
    (tested_survival_observable hR hr) hpair hends hlocal
  have hE : chance μ (univ ∩ testedSurvival W ((windowQueries W).length + 1)) = chance μ (Survives W) := by
    simp only [univ_inter, testedSurvival, min_self, survives_at_last]
    rw [inter_comm]
    exact chance_inter_support (uniform_supported (fibre W)) _
  change chance μ (univ ∩ testedSurvival W ((windowQueries W).length + 1)) ≤ _ at bound
  rwa [hE, List.length_map, hc, show chance μ univ = 1 by simp [chance], mul_one] at bound

end LuceCycles.TwoPaths.FiniteCoreProof
