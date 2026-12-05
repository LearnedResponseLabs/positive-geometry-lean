-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Intervals

open Equiv Relation
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ}

theorem original_secondary_mem {G : PartialGraph n} {i : Fin n} (ha : W.arr = .fastLast) :
    i ∈ originalSecondaryHeads W G ↔ W.rows i = 1 ∧
      (openHead G W.mark₁ = some i ∨ openHead G W.mark₂ = some i) := by
  simp [originalSecondaryHeads, ha, List.mem_filterMap, and_comm]
  intro _
  exact or_congr eq_comm eq_comm

theorem original_secondary_length (G : PartialGraph n) :
    (originalSecondaryHeads W G).length ≤ 2 := by
  unfold originalSecondaryHeads
  split
  · exact (List.length_filter_le _ _).trans (List.length_filterMap_le _ _)
  · simp

theorem secondary_slot_unique (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    {t u : Fin (windowQueries W).length} {i : Fin n}
    (ht : ((windowQueries W).get t).2 = some i) (hu : ((windowQueries W).get u).2 = some i) :
    t = u := by
  have cannot_repeat (a b : Fin (windowQueries W).length)
      (hab : a.val < b.val) (ha : ((windowQueries W).get a).2 = some i)
      (hb : ((windowQueries W).get b).2 = some i) : False := by
    let q := (windowQueries W).get a
    have row_a : queryRow σ q = i := by unfold q queryRow; rw [ha]; rfl
    have row_b : queryRow σ ((windowQueries W).get b) = i := by unfold queryRow; rw [hb]; rfl
    obtain ⟨hfa, _⟩ := query_free_ends sc hR hr hf a
    obtain ⟨hfb, _⟩ := query_free_ends sc hR hr hf b
    have e : (windowState W σ (a.val + 1)).edge i = some (σ i) := by
      rw [query_as_edge a]
      exact extendGraph_edge.mpr (Or.inr ⟨row_a ▸ hfa, row_a.symm, rfl⟩)
    have eb := state_extends (Nat.succ_le_of_lt hab) b.isLt.le i (σ i) e
    have free : FreeLabel (windowState W σ b.val) i := row_b ▸ hfb
    rw [free] at eb
    cases eb
  rcases lt_trichotomy t.val u.val with h | h | h
  · exact (cannot_repeat t u h ht hu).elim
  · exact Fin.ext h
  · exact (cannot_repeat u t h hu ht).elim

theorem prescription_count (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) {start finish : ℕ} {G : PartialGraph n} :
    (((windowQueries W).drop start).take (finish - start)).countP
      (fun q => q.2.any fun i => (originalSecondaryHeads W G).contains i) ≤ 2 := by
  let qs := windowQueries W
  let segment := (qs.drop start).take (finish - start)
  let heads := originalSecondaryHeads W G
  have unique : qs.Pairwise (fun a b => ∀ i, a.2 = some i → b.2 = some i → False) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab i hqa hqb
    have e := secondary_slot_unique sc hR hr hf
      (t := ⟨a, ha⟩) (u := ⟨b, hb⟩) hqa hqb
    exact (Nat.ne_of_lt hab) (congrArg Fin.val e)
  have nodup : (qs.filterMap Prod.snd).Nodup :=
    unique.filterMap Prod.snd (by
      intro a b h i hi j hj he
      subst j
      exact h i hi hj)
  have hsub : List.Sublist segment qs := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  let picked := (segment.filterMap Prod.snd).filter heads.contains
  have nodup' : picked.Nodup := ((hsub.filterMap _).nodup nodup).filter _
  have hset : picked.toFinset ⊆ heads.toFinset := by
    intro i hi
    have hm : i ∈ picked := List.mem_toFinset.mp hi
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.mem_filter.mp hm).2)
  have count : segment.countP (fun q => q.2.any heads.contains) = picked.length := by
    unfold picked
    rw [← List.countP_eq_length_filter, List.countP_filterMap]
    congr 1
    funext q
    cases q.2 <;> rfl
  change segment.countP _ ≤ 2
  rw [count, ← List.toFinset_card_of_nodup nodup']
  exact (Finset.card_le_card hset).trans (le_trans (List.toFinset_card_le heads) (original_secondary_length G))

theorem fast_last_head_parts {t : Fin (windowQueries W).length} (ha : W.arr = .fastLast)
    (hs : σ ∈ SurvivesThrough W t.val)
    {v h : Fin n} (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)))
    (hh : openHead (windowState W σ t.val) v = some h) :
    (index h ≤ n / 2 ∧ W.rows h = 0) ∨ (n - n / 2 < index h ∧ W.rows h = 1) :=
  (live_guards t hs).2.2 ha v hv h hh

theorem original_secondary_deadline (sc : ScheduleConsistency) (ha : W.arr = .fastLast)
    (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    {j M : ℕ} (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ - W.R)
    (hu : UpperDeadlines W.arr W.R M W.b)
    (hs : σ ∈ SurvivesThrough W (cutDepth (windowQueries W) j))
    {i : Fin n} (hi : i ∈ originalSecondaryHeads W (windowState W σ (cutDepth (windowQueries W) j)))
    (ht : cutDepth (windowQueries W) j < (windowQueries W).length) :
    W.rows i = 1 ∧ n - j < W.b i ∧ W.b i ≤ n - j + M := by
  obtain ⟨hp, hheads⟩ := (original_secondary_mem ha).mp hi
  have bound (v : Fin n) (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)))
      (hh : openHead (windowState W σ (cutDepth (windowQueries W) j)) v = some i) :
      n - j < W.b i ∧ W.b i ≤ n - j + M := by
    have shape := fast_last_head_parts (t := ⟨_, ht⟩) ha hs hv hh
    have high := shape.resolve_left (fun h => by rw [hp] at h; exact Nat.noConfusion h.2)
    have hjhi : j ≤ W.s₂ + W.R := by omega
    have hc := (sc W s₁ σ hR hr hf).1 j hlo hjhi
    have hl := free_secondary_row_at_cut ha hf hp (hc ▸ (head_spec hh).1)
    have range := cut_supply_range hr hlo hjhi
    simp only [SupplyRange, ha, reduceCtorEq, if_false] at range
    have hjn := (window_subtractions hr).2
    let rank : Fin n := ⟨j - 1, by omega⟩
    have hj : index rank = j := by change (j - 1) + 1 = j; omega
    refine ⟨hl, ?_⟩
    rw [← hj]
    apply hu ha rank
    · rw [hj]
      have hd : 2 * (n / 2) ≤ n := by omega
      have hlow : n + W.R ≤ j + n / 2 := by omega
      have lowReal : (n : ℝ) + W.R ≤ j + ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hlow
      have halfReal : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hd
      linarith
    · rw [hj]
      omega
    · rw [hj]
      have checkpoint := survives_mono (cut_depth_antitone hhi) hs
      have geo := (window_mark_geometry sc W s₁ σ hR hr hf checkpoint).1 v hv j hlo hhi
      obtain ⟨a, hcoord, hja⟩ := geo.2 i hh
      have hlow : ¬ index i ≤ n / 2 := by have := high.1; omega
      have coord : windowCoordinate W.arr i = some (index i) := by
        simp [ha, windowCoordinate, hlow, high.1]
      rw [coord] at hcoord
      rw [Option.some.inj hcoord]
      exact hja
  exact ⟨hp, hheads.elim (bound W.mark₁ (by simp)) (bound W.mark₂ (by simp))⟩

theorem secondary_deadline_slot (ha : W.arr = .fastLast) (hr : WindowRange W s₁)
    {j M : ℕ} (hlo : W.s₂ - W.R - W.N ≤ j - M) (hhi : j ≤ W.s₂ + W.R)
    {i : Fin n} (hp : W.rows i = 1) (hl : n - j < W.b i)
    (hu : W.b i ≤ n - j + M) (hm : M ≤ j) :
    ∃ t : Fin (windowQueries W).length, ((windowQueries W).get t).2 = some i := by
  have hjn : j ≤ n := hhi.trans (window_subtractions hr).2
  have hsub := (window_subtractions hr).1
  let r : Fin n := ⟨n - W.b i, by omega⟩
  have hind : index r = n + 1 - W.b i := by change (n - W.b i) + 1 = _; omega
  have hmem : (r, some i) ∈ windowQueries W := by
    apply mem_window_queries.mpr
    change index r ≤ _ ∧ _ < index r + _ ∧ W.arr = .fastLast ∧ W.rows i = 1 ∧ _
    rw [hind]
    exact ⟨by omega, by omega, ha, hp, by omega⟩
  obtain ⟨t, ht⟩ := List.mem_iff_get.mp hmem
  exact ⟨t, by rw [ht]⟩

theorem slot_within_cuts {j M : ℕ} {t : Fin (windowQueries W).length} {i : Fin n}
    (hq : ((windowQueries W).get t).2 = some i) (hjn : j ≤ n) (hm : M ≤ j)
    (hl : n - j < W.b i) (hu : W.b i ≤ n - j + M) :
    cutDepth (windowQueries W) j ≤ t.val ∧ t.val < cutDepth (windowQueries W) (j - M) := by
  let q := (windowQueries W).get t
  have hp := (mem_window_queries.mp (List.get_mem _ _ : q ∈ windowQueries W)).2.2
  change (match ((windowQueries W).get t).2 with | none => True | some _ => _) at hp
  rw [hq] at hp
  have hb := hp.2.2
  have hqle : index q.1 ≤ n := Nat.succ_le_of_lt q.1.isLt
  constructor
  · apply Nat.le_of_not_gt
    intro e
    have ho := (depth_query_iff j t).mp e
    omega
  · apply (depth_query_iff (j - M) t).mpr
    omega

theorem head_after_singleton_answer (sc : ScheduleConsistency) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length)
    {v : Fin n}
    (hv : ¬ FreeSlot (windowState W σ t.val) v)
    (hh : openHead (windowState W σ t.val) v = some (queryRow σ ((windowQueries W).get t)))
    (hsg : IsSingleton (windowState W σ t.val) (queryRank σ ((windowQueries W).get t))) :
    openHead (windowState W σ (t.val + 1)) v = some (queryRank σ ((windowQueries W).get t)) := by
  let q := (windowQueries W).get t
  have hne : queryRow σ q ≠ queryRank σ q := by
    intro e
    rw [e] at hh
    exact head_has_incoming hv hh hsg.2
  obtain ⟨hi, _⟩ := query_free_ends sc hR hr hf t
  rw [query_as_edge t]
  have he := (step_edge_iff (query_row_image (σ := σ) q) hi (u := queryRow σ q)
    (v := queryRank σ q)).mpr (Or.inr ⟨rfl, rfl⟩)
  exact head_eq_of_reaches (step_label_free (query_row_image q) hi hsg.1 hne)
    ((reaches_mono (extendGraph_extends _) (head_spec hh).2).tail he)

/-- Primary heads persist and a prescribed secondary answer gives a new
primary head by the end of the prefix (9.8c, 3509–3526). -/
theorem heads_after_prescriptions (sc : ScheduleConsistency) (ha : W.arr = .fastLast)
    (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    {j M : ℕ} (hlo : W.s₂ - W.R - W.N ≤ j - M) (hhi : j ≤ W.s₂ - W.R) (hm : M ≤ j)
    (hu : UpperDeadlines W.arr W.R M W.b)
    (ht : cutDepth (windowQueries W) j < (windowQueries W).length) :
    let start := cutDepth (windowQueries W) j
    let middle := cutDepth (windowQueries W) (j - M)
    let heads := originalSecondaryHeads W (windowState W σ start)
    σ ∈ SurvivesThrough W start →
    σ ∈ intervalRetained W heads start middle → σ ∈ SurvivesThrough W (middle - 1) →
    ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∃ h,
      openHead (windowState W σ middle) v = some h ∧ W.rows h = 0 ∧
        ((∃ i ∈ heads, openHead (windowState W σ start) v = some i) → j - M ≤ W.b h) := by
  intro start middle heads hs hret hprev v hv
  have hsm : start ≤ middle := cut_depth_antitone (Nat.sub_le _ _)
  have hmle : middle ≤ (windowQueries W).length := cut_depth_le_length _ _
  obtain ⟨i, hi⟩ := open_mark_head hr ht.le hs hv
  rcases fast_last_head_parts (t := ⟨start, ht⟩) ha hs hv hi with hp | hp
  · have hh := primary_fixed_in_retained sc hR hr hf hret le_rfl hsm hmle hprev hv hi hp.2
    refine ⟨i, hh, hp.2, ?_⟩
    rintro ⟨k, hk, hki⟩
    have e : i = k := Option.some.inj (hi.symm.trans hki)
    subst k
    have e' := (original_secondary_mem ha).mp hk
    rw [hp.2] at e'
    cases e'.1
  · have hmark : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
    have hpres : i ∈ heads := (original_secondary_mem ha).mpr
      ⟨hp.2, hmark.elim (fun e => Or.inl (e ▸ hi)) (fun e => Or.inr (e ▸ hi))⟩
    obtain ⟨_, hlow, hhigh⟩ := original_secondary_deadline sc ha hR hr hf
      (show W.s₂ - W.R - W.N ≤ j by omega) hhi hu hs hpres ht
    obtain ⟨t, hq⟩ := secondary_deadline_slot ha hr hlo (show j ≤ W.s₂ + W.R by omega)
      hp.2 hlow hhigh hm
    have hjn : j ≤ n := (show j ≤ W.s₂ + W.R by omega).trans (window_subtractions hr).2
    obtain ⟨hst, htm⟩ := slot_within_cuts hq hjn hm hlow hhigh
    have ht_live := survives_mono (show t.val ≤ middle - 1 by omega) hprev
    have curr := fixed_head_interval sc hR hr hf hst t.isLt.le hi (by
      intro u hstart hut hhead
      have hum : u.val < middle := hut.trans htm
      have hu_live := survives_mono (show u.val ≤ middle - 1 by omega) hprev
      have allow := retain_answer hret u hstart hum hu_live
      cases hqu : ((windowQueries W).get u).2 with
      | none => exact allowed_primary_row hqu allow hv hhead
      | some k =>
        intro e
        have e' : k = i := by unfold queryRow at e; rw [hqu] at e; exact e
        subst k
        have eq := secondary_slot_unique sc hR hr hf hqu hq
        exact (Nat.ne_of_lt hut) (congrArg Fin.val eq))
    have allow := retain_answer hret t hst htm ht_live
    let q := (windowQueries W).get t
    have prescribed : IsPrescription heads q := ⟨i, hpres, hq⟩
    have allowed : answer σ q ∈ singletonAnswers W (windowState W σ t.val) q := by
      change (match ((windowQueries W).get t).2 with | none => _ | some _ => _) at allow
      rw [hq] at allow
      exact allow prescribed
    have geom := no_checkpoint_failure (survives_mono (cut_depth_antitone hhi) hs)
    have hdepth : cutDepth (windowQueries W) (W.s₂ - W.R) ≤ t.val :=
      (cut_depth_antitone hhi).trans hst
    have incoming := incoming_extends (state_extends hdepth t.isLt.le) (marked_has_incoming geom hv)
    have hsg : IsSingleton (windowState W σ t.val) (answer σ q) := allowed.2.1
    have helig := allowed.2.2
    change (match ((windowQueries W).get t).2 with | none => _ | some _ => _) at helig
    rw [hq] at helig
    have hrow : queryRow σ q = i := by unfold queryRow q; rw [hq]; rfl
    have hrank : queryRank σ q = answer σ q := by unfold queryRank q; rw [hq]; rfl
    have hh := head_after_singleton_answer sc hR hr hf t incoming
      (hrow.symm ▸ curr) (hrank.symm ▸ hsg)
    rw [hrank] at hh
    have hfinal := primary_fixed_in_retained sc hR hr hf hret
      (show start ≤ t.val + 1 by omega) (Nat.succ_le_of_lt htm) hmle hprev hv hh helig.2.1
    have habove := (depth_query_iff (j - M) t).mp htm
    change j - M < index q.1 at habove
    exact ⟨answer σ q, hfinal, helig.2.1, fun _ => (show j - M ≤ index q.1 - 1 by omega).trans helig.2.2.2⟩

theorem fast_last_prescribed_slots (sc : ScheduleConsistency) : FastLastPrescriptions := by
  intro n W s₁ j σ ha hR hr hf hj hu qs start middle heads hs
  obtain ⟨_, hlo, hhi, hlen⟩ := start_cut_bounds hr hj
  have hlt := interval_has_answer hr hj
  have hroot : start < qs.length := hlt.trans_le (cut_depth_le_length _ _)
  have hM : secondaryLength W.arr W.w ≤ intervalLength W.arr W.w := Nat.le_add_left _ _
  have hsub : W.s₂ - W.R - W.N ≤ j - secondaryLength W.arr W.w := by omega
  have hM' : secondaryLength W.arr W.w ≤ j := hM.trans hlen
  refine ⟨prescription_count sc hR hr hf, ?_, ?_⟩
  · rintro t ⟨i, hi, hq⟩
    obtain ⟨_, hl, hu'⟩ := original_secondary_deadline sc ha hR hr hf (by omega) hhi hu hs hi hroot
    have hjn : j ≤ n := (show j ≤ W.s₂ + W.R by omega).trans (window_subtractions hr).2
    exact slot_within_cuts hq hjn hM' hl hu'
  · intro hret hsurv
    exact heads_after_prescriptions sc ha hR hr hf hsub hhi hM' hu hroot hs hret
      (survives_mono (Nat.sub_le _ _) hsurv)

theorem fast_last_interval_ends (sc : ScheduleConsistency) : EndingSwitchFastLast := by
  intro n W s₁ j σ ha hR hr hf hj hg hu qs start finish heads hs hret
  let middle := cutDepth qs (j - secondaryLength W.arr W.w)
  obtain ⟨_, hlo, hhi, hjlen⟩ := start_cut_bounds hr hj
  have hlt : start < finish := interval_has_answer hr hj
  have hfin : finish ≤ qs.length := cut_depth_le_length _ _
  have hroot : start < qs.length := hlt.trans_le hfin
  have hM : secondaryLength W.arr W.w ≤ intervalLength W.arr W.w := Nat.le_add_left _ _
  have hmid : middle ≤ finish := cut_depth_antitone (Nat.sub_le_sub_left hM j)
  have href : σ ∈ intervalRetained W heads start middle :=
    fun t ht ht' => hret t ht (ht'.trans_le hmid)
  have hcut := (sc W s₁ σ hR hr hf).1 (j - intervalLength W.arr W.w) hlo (by omega)
  have hands (hprev : σ ∈ SurvivesThrough W (finish - 1)) :
      SwitchReady W (windowState W σ finish) := by
    apply switch_of_primary_heads hcut
    intro v hv
    obtain ⟨i, hi⟩ := open_mark_head hr hroot.le hs hv
    rcases fast_last_head_parts (t := ⟨start, hroot⟩) ha hs hv hi with hp | hp
    · have keep := primary_fixed_in_retained sc hR hr hf hret le_rfl hlt.le hfin hprev hv hi hp.2
      have checkpoint := survives_mono (cut_depth_antitone hhi) hs
      have geom := (window_mark_geometry sc W s₁ σ hR hr hf checkpoint).1 v hv j (by omega) hhi
      obtain ⟨a, ha', hja⟩ := geom.2 i hi
      have e : n + 1 - index i = a := by simpa [windowCoordinate, ha, hp.1] using ha'
      have bound := hg i (Or.inr hp.1) (by simpa [nominalRank, ha, e] using hja)
      have hlen : primaryLength W.w ≤ intervalLength W.arr W.w := Nat.le_add_right _ _
      exact ⟨i, keep, hp.2, (Nat.sub_le_sub_left hlen j).trans bound⟩
    · have hmark : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
      have hpres : i ∈ heads := (original_secondary_mem ha).mpr
        ⟨hp.2, hmark.elim (fun e => Or.inl (e ▸ hi)) (fun e => Or.inr (e ▸ hi))⟩
      have hMP : secondaryLength W.arr W.w ≤ j := hM.trans hjlen
      obtain ⟨h, hh, hpr, hb⟩ := heads_after_prescriptions sc ha hR hr hf
        (by omega) hhi hMP hu hroot hs href (survives_mono (Nat.sub_le_sub_right hmid 1) hprev) v hv
      have keep := primary_fixed_in_retained sc hR hr hf hret
        (cut_depth_antitone (Nat.sub_le _ _)) hmid hfin hprev hv hh hpr
      exact ⟨h, keep, hpr, (Nat.sub_le_sub_left hM j).trans (hb ⟨i, hpres, hi⟩)⟩
  refine ⟨?_, hands⟩
  intro hsurv
  exact (live_paths (range_marks_distinct hr) hfin hsurv).2.2
    (hands (survives_mono (Nat.sub_le _ _) hsurv))

end LuceCycles.TwoPaths.MarkedPaths
