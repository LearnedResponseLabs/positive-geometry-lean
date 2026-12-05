-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.MarkedPaths.Geometry
import Mathlib.Data.Finset.Sort

open Equiv Relation
open LuceCycles.Tier2
open scoped BigOperators

namespace LuceCycles.TwoPaths.MarkedPaths

variable {n : ℕ} {W : WindowData n} {σ : Perm (Fin n)} {s₁ : ℕ} {v : Fin n}

/-- After a jump, its new tail remains free until its rank is queried.
A later tail query therefore has rank at most that new tail (9.8c, 3409–3419). -/
theorem jump_rank_gap (sc : ScheduleConsistency) (ha : W.arr = .fastFirst)
    (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    {t u : Fin (windowQueries W).length} (htu : t < u)
    (ht : IsTailQuery (windowState W σ t.val) v ((windowQueries W).get t))
    (hj : answer σ ((windowQueries W).get t) ∈ singletonAnswers W (windowState W σ t.val)
      ((windowQueries W).get t))
    (hu : IsTailQuery (windowState W σ u.val) v ((windowQueries W).get u)) :
    (index ((windowQueries W).get u).1 : ℝ) + W.w ≤ index ((windowQueries W).get t).1 := by
  let q := (windowQueries W).get t
  let q' := (windowQueries W).get u
  let i := answer σ q
  have hrank : σ i = q.1 := by
    unfold i answer
    rw [ht.1]
    exact σ.apply_symm_apply q.1
  have hrow : queryRow σ q = i := by unfold queryRow; rw [ht.1]; rfl
  obtain ⟨hi, _⟩ := query_free_ends sc hR hr hf t
  have edge : (windowState W σ (t.val + 1)).edge i = some q.1 := by
    rw [query_as_edge t]
    exact extendGraph_edge.mpr (Or.inr ⟨hrow ▸ hi, hrow.symm, hrank⟩)
  have old_path : Reaches (windowState W σ (t.val + 1)) q.1 v :=
    reaches_mono (state_extends (Nat.le_succ t.val) (Nat.succ_le_of_lt t.isLt)) (tail_spec ht.2).2
  have reaches : Reaches (windowState W σ u.val) i v :=
    reaches_mono (state_extends (Nat.succ_le_of_lt htu) u.isLt.le) (old_path.head edge)
  have bound : index q'.1 ≤ index i := by
    by_contra! h
    have hs := (sc W s₁ σ hR hr hf).2.2 u
    dsimp only at hs
    rw [hu.1] at hs
    have free : FreeSlot (windowState W σ u.val) i := by
      rw [hs.1]
      intro a e
      obtain ⟨_, hp | ⟨wrong, _⟩⟩ := revealed_edge_iff.mp e
      · exact (not_lt_of_ge h.le) hp.2
      · rw [ha] at wrong
        cases wrong
    have eq := Option.some.inj ((tail_eq_of_reaches state_completion free reaches).symm.trans hu.2)
    exact (Nat.ne_of_lt h) (congrArg index eq)
  have size := hj.2.2
  change (match q.2 with | none => _ | some _ => _) at size
  rw [ht.1, if_pos ha] at size
  change (index i : ℝ) ≤ (index q.1 : ℝ) - W.w at size
  have hb : (index q'.1 : ℝ) ≤ index i := by exact_mod_cast bound
  change (index q'.1 : ℝ) + W.w ≤ index q.1
  linarith

private theorem span_of_gaps {m : ℕ} (x : Fin m → ℝ) {w low high : ℝ}
    (hgap : ∀ a b, a < b → x b + w ≤ x a)
    (hlo : ∀ a, low ≤ x a) (hhi : ∀ a, x a ≤ high) (hm : 0 < m) :
    ((m - 1 : ℕ) : ℝ) * w ≤ high - low := by
  let first : Fin m := ⟨0, hm⟩
  have step : ∀ k (hk : k < m), x ⟨k, hk⟩ + (k : ℝ) * w ≤ x first := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [first]
    | succ k ih =>
      intro hk
      have hlt : k < m := Nat.lt_of_succ_lt hk
      have h := hgap ⟨k, hlt⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
      have b := ih hlt
      push_cast
      linarith
  have hb : m - 1 < m := by omega
  have hf := step (m - 1) hb
  have h₁ := hlo ⟨m - 1, hb⟩
  have h₂ := hhi first
  linarith

theorem fast_first_jumps_bound (sc : ScheduleConsistency) : JumpsLe := by
  classical
  intro n W s₁ σ ha hR hw hr hf v _hv
  let jumps := Finset.univ.filter fun t : Fin (windowQueries W).length =>
    EnteredQuery W σ t.val ∧ IsTailQuery (windowState W σ t.val) v ((windowQueries W).get t) ∧
      answer σ ((windowQueries W).get t) ∈
        singletonAnswers W (windowState W σ t.val) ((windowQueries W).get t)
  have count : jumpCount W σ v = jumps.card := by
    unfold jumpCount countEntered jumps
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ _ _ _ _
  rw [count]
  by_cases hm : 0 < jumps.card
  · let embed := jumps.orderEmbOfFin rfl
    let x (a : Fin jumps.card) : ℝ := index ((windowQueries W).get (embed a)).1
    have hgap (a b : Fin jumps.card) (hab : a < b) : x b + W.w ≤ x a := by
      have mem_a := Finset.mem_filter.mp (jumps.orderEmbOfFin_mem rfl a)
      have mem_b := Finset.mem_filter.mp (jumps.orderEmbOfFin_mem rfl b)
      exact jump_rank_gap sc ha hR hr hf (embed.strictMono hab) mem_a.2.2.1 mem_a.2.2.2 mem_b.2.2.1
    have hlo (a : Fin jumps.card) : ((W.s₂ - W.R - W.N : ℕ) : ℝ) ≤ x a := by
      dsimp only [x]
      exact_mod_cast (query_rank_bounds hr (embed a)).1.le
    have hhi (a : Fin jumps.card) : x a ≤ ((W.s₂ + W.R : ℕ) : ℝ) := by
      dsimp only [x]
      exact_mod_cast (query_rank_bounds hr (embed a)).2
    have hs := span_of_gaps x hgap hlo hhi hm
    have hsub := (window_subtractions hr).1
    have e : (W.s₂ - W.R - W.N) + (W.N + 2 * W.R) = W.s₂ + W.R := by omega
    have er : ((W.s₂ - W.R - W.N : ℕ) : ℝ) + ((W.N + 2 * W.R : ℕ) : ℝ) =
        ((W.s₂ + W.R : ℕ) : ℝ) := by exact_mod_cast e
    have hd := (le_div_iff₀ hw).2 (show ((jumps.card - 1 : ℕ) : ℝ) * W.w ≤
      ((W.N + 2 * W.R : ℕ) : ℝ) by linarith)
    have ec : ((jumps.card - 1 : ℕ) : ℝ) + 1 = (jumps.card : ℝ) := by
      exact_mod_cast (show (jumps.card - 1) + 1 = jumps.card by omega)
    linarith
  · have hz : jumps.card = 0 := by omega
    rw [hz, Nat.cast_zero]
    positivity

/-- The relevant free end is again in the deterministic part
when it can contribute another success of the given kind. -/
def enoughForSuccess (W : WindowData n) (G : PartialGraph n) (v : Fin n) (secondary : Bool) : Prop :=
  if secondary then ∃ h, openHead G v = some h ∧ W.rows h = 1
  else ∃ l, openTail G v = some l ∧ windowPart W.arr l = 0

theorem success_consumes_readiness (sc : ScheduleConsistency) (ha : W.arr = .fastLast)
    (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    (t : Fin (windowQueries W).length) {secondary : Bool}
    (hkind : ((windowQueries W).get t).2.isSome = secondary)
    (hd : IsDeterministicQuery (windowState W σ t.val) v ((windowQueries W).get t))
    (hs : answer σ ((windowQueries W).get t) ∈
      singletonAnswers W (windowState W σ t.val) ((windowQueries W).get t)) :
    enoughForSuccess W (windowState W σ t.val) v secondary ∧
      ¬ enoughForSuccess W (windowState W σ (t.val + 1)) v secondary := by
  let q := (windowQueries W).get t
  let G := windowState W σ t.val
  let H := windowState W σ (t.val + 1)
  let i := queryRow σ q
  let r := queryRank σ q
  have hir := query_row_image (σ := σ) q
  obtain ⟨hi, _⟩ := query_free_ends sc hR hr hf t
  have hstate : H = extendGraph G σ (fun u _ => u = i) := query_as_edge t
  have he : H.edge i = some r := by
    rw [hstate]
    exact (step_edge_iff hir hi).mpr (Or.inr ⟨rfl, rfl⟩)
  have ext := state_extends (W := W) (σ := σ) (Nat.le_succ t.val) (Nat.succ_le_of_lt t.isLt)
  have hsched := (sc W s₁ σ hR hr hf).2.2 t
  dsimp only at hsched
  cases hq : q.2 with
  | none =>
    change q.2.isSome = secondary at hkind
    rw [hq] at hkind
    subst secondary
    have ht : openTail G v = some q.1 := hd.elim And.right
      (fun ⟨k, hk, _⟩ => by rw [hq] at hk; cases hk)
    have hp : windowPart W.arr q.1 = 0 := by
      change ((windowQueries W).get t).2 = none at hq
      rw [hq] at hsched
      exact hsched.2.1
    have hrow : i = answer σ q := by unfold i queryRow; rw [hq]; rfl
    have hrank : r = q.1 := by unfold r queryRank; rw [hq]; rfl
    have sg : IsSingleton G i := hrow.symm ▸ hs.2.1
    have low := hs.2.2
    change (match q.2 with | none => _ | some _ => _) at low
    rw [hq, if_neg (ha ▸ (by decide : Arrangement.fastLast ≠ .fastFirst))] at low
    have low' : index i ≤ n / 2 := hrow.symm ▸ low
    have hip : windowPart W.arr i = 1 := by rw [ha]; exact if_pos low'
    have hne : r ≠ i := by
      intro e
      rw [← e, hrank, hp] at hip
      cases hip
    have new : openTail H v = some i := by
      refine tail_eq_of_reaches state_completion ?_ ?_
      · rw [hstate]
        exact step_slot_free hir hi sg.2 hne
      · exact (reaches_mono ext (tail_spec ht).2).head (hrank ▸ he)
    refine ⟨⟨q.1, ht, hp⟩, ?_⟩
    rintro ⟨l, hl, hlp⟩
    have el : i = l := Option.some.inj (new.symm.trans hl)
    rw [← el, hip] at hlp
    cases hlp
  | some k =>
    change q.2.isSome = secondary at hkind
    rw [hq] at hkind
    subst secondary
    have hrow : i = k := by unfold i queryRow; rw [hq]; rfl
    have hrank : r = answer σ q := by unfold r queryRank; rw [hq]; rfl
    have hh : openHead G v = some i := by
      rcases hd with ⟨hna, _⟩ | ⟨a, ea, h⟩
      · rw [hq] at hna
        cases hna
      · rw [hq] at ea
        rw [hrow, Option.some.inj ea]
        exact h
    have hp : W.rows i = 1 := by
      change ((windowQueries W).get t).2 = some k at hq
      rw [hq] at hsched
      rw [hrow]
      exact hsched.2.2.1
    have sg : IsSingleton G r := hrank.symm ▸ hs.2.1
    have el := hs.2.2
    change (match q.2 with | none => _ | some _ => _) at el
    rw [hq] at el
    have rp : W.rows r = 0 := hrank.symm ▸ el.2.1
    have hne : i ≠ r := by intro eq; rw [eq, rp] at hp; cases hp
    have new : openHead H v = some r := by
      refine head_eq_of_reaches ?_ ((reaches_mono ext (head_spec hh).2).tail he)
      rw [hstate]
      exact step_label_free hir hi sg.1 hne
    refine ⟨⟨i, hh, hp⟩, ?_⟩
    rintro ⟨h, ho, hb⟩
    have eh : r = h := Option.some.inj (new.symm.trans ho)
    rw [← eh, rp] at hb
    cases hb

theorem no_incidence_keeps_blocked (sc : ScheduleConsistency)
    (hR : 0 < W.R) (hr : WindowRange W s₁) (hf : σ ∈ fibre W)
    (t : Fin (windowQueries W).length) (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)))
    (hlive : EnteredQuery W σ t.val) (secondary : Bool)
    (hn : ¬ (((windowQueries W).get t).2.isSome = !secondary ∧
      IsIncidence (windowState W σ t.val) v ((windowQueries W).get t)
        (answer σ ((windowQueries W).get t)))) :
    ¬ enoughForSuccess W (windowState W σ t.val) v secondary →
      ¬ enoughForSuccess W (windowState W σ (t.val + 1)) v secondary := by
  intro blocked
  let q := (windowQueries W).get t
  let G := windowState W σ t.val
  let H := windowState W σ (t.val + 1)
  let i := queryRow σ q
  let r := queryRank σ q
  have hir := query_row_image (σ := σ) q
  obtain ⟨hi, _⟩ := query_free_ends sc hR hr hf t
  have hstate : H = extendGraph G σ (fun u _ => u = i) := query_as_edge t
  have ext := state_extends (W := W) (σ := σ) (Nat.le_succ t.val) (Nat.succ_le_of_lt t.isLt)
  have hmark : v = W.mark₁ ∨ v = W.mark₂ := by simpa using hv
  have hclosed : ¬ ClosedComponent G v := by
    have hv' := (live_paths (range_marks_distinct hr) t.isLt.le (entered_survives hlive)).2.1
    intro h
    exact hv' (hmark.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h)))
  have hsched := (sc W s₁ σ hR hr hf).2.2 t
  dsimp only at hsched
  cases secondary with
  | false =>
    obtain ⟨l, hl⟩ := tails_of_open state_completion hclosed
    have hne : r ≠ l := by
      intro e
      cases hq : q.2 with
      | none =>
        have hrank : r = q.1 := by unfold r queryRank; rw [hq]; rfl
        change ((windowQueries W).get t).2 = none at hq
        rw [hq] at hsched
        exact blocked ⟨l, hl, e ▸ (hrank.symm ▸ hsched.2.1)⟩
      | some k =>
        have hrank : r = answer σ q := by unfold r queryRank; rw [hq]; rfl
        apply hn
        change q.2.isSome = true ∧ IsIncidence G v q (answer σ q)
        rw [IsIncidence, hq]
        exact ⟨rfl, (hrank.symm.trans e).symm ▸ hl⟩
    have still : openTail H v = some l := by
      refine tail_eq_of_reaches state_completion ?_ (reaches_mono ext (tail_spec hl).2)
      rw [hstate]
      exact step_slot_free hir hi (tail_spec hl).1 hne
    rintro ⟨l', hl', hp⟩
    have e := Option.some.inj (hl'.symm.trans still)
    exact blocked ⟨l, hl, e ▸ hp⟩
  | true =>
    obtain ⟨h, hh⟩ := heads_of_open state_completion hclosed
    have hne : i ≠ h := by
      intro e
      cases hq : q.2 with
      | none =>
        have hrow : i = answer σ q := by unfold i queryRow; rw [hq]; rfl
        apply hn
        change q.2.isSome = false ∧ IsIncidence G v q (answer σ q)
        rw [IsIncidence, hq]
        exact ⟨rfl, (hrow.symm.trans e).symm ▸ hh⟩
      | some k =>
        have hrow : i = k := by unfold i queryRow; rw [hq]; rfl
        change ((windowQueries W).get t).2 = some k at hq
        rw [hq] at hsched
        exact blocked ⟨h, hh, e ▸ (hrow.symm ▸ hsched.2.2.1)⟩
    have still : openHead H v = some h := by
      refine head_eq_of_reaches ?_ (reaches_mono ext (head_spec hh).2)
      rw [hstate]
      exact step_label_free hir hi (head_spec hh).1 hne
    rintro ⟨h', hh', hp⟩
    have e := Option.some.inj (hh'.symm.trans still)
    exact blocked ⟨h, hh, e ▸ hp⟩

private theorem prefix_count_step {m k : ℕ} (S : Finset (Fin m)) (hk : k < m) :
    (S.filter fun t => t.val < k + 1).card =
      (S.filter fun t => t.val < k).card + if ⟨k, hk⟩ ∈ S then 1 else 0 := by
  let t : Fin m := ⟨k, hk⟩
  by_cases ht : t ∈ S
  · have e : (S.filter fun a => a.val < k + 1) = insert t (S.filter fun a => a.val < k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha, hv⟩
        by_cases h : a.val < k
        · exact Or.inr ⟨ha, h⟩
        · exact Or.inl (Fin.ext (by change a.val = k; omega))
      · rintro (rfl | ⟨ha, hv⟩)
        · exact ⟨ht, Nat.lt_succ_self _⟩
        · exact ⟨ha, Nat.lt_succ_of_lt hv⟩
    rw [e, Finset.card_insert_of_notMem (by simp [t]), if_pos ht]
  · have e : (S.filter fun a => a.val < k + 1) = S.filter fun a => a.val < k := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hv⟩
        refine ⟨ha, ?_⟩
        by_contra! hn
        have e : a = t := Fin.ext (by change a.val = k; omega)
        exact ht (e ▸ ha)
      · exact fun ⟨ha, hv⟩ => ⟨ha, Nat.lt_succ_of_lt hv⟩
    rw [e, if_neg ht, Nat.add_zero]

/-- One more success of a given kind requires an intervening incidence
of the opposite kind. A terminal answer is counted among the successful
singleton selections (9.8c, 3436–3454). -/
theorem singleton_success_bound (sc : ScheduleConsistency) : SuccessesLeIncidences := by
  classical
  intro n W s₁ σ ha hR hr hf v hv secondary
  let qs := windowQueries W
  let stop := (firstStop W σ).1.depth
  let S := Finset.univ.filter fun t : Fin qs.length => EnteredQuery W σ t.val ∧
    (qs.get t).2.isSome = secondary ∧ IsDeterministicQuery (windowState W σ t.val) v (qs.get t) ∧
      answer σ (qs.get t) ∈ singletonAnswers W (windowState W σ t.val) (qs.get t)
  let I := Finset.univ.filter fun t : Fin qs.length => EnteredQuery W σ t.val ∧
    (qs.get t).2.isSome = !secondary ∧
      IsIncidence (windowState W σ t.val) v (qs.get t) (answer σ (qs.get t))
  have eS : successCount W σ v secondary = S.card := by
    unfold successCount countEntered S qs
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ _ _ _ _
  have eI : incidenceCount W σ v (!secondary) = I.card := by
    unfold incidenceCount countEntered I qs
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ _ _ _ _
  rw [eS, eI]
  have hstop : stop ≤ qs.length :=
    (first_stop_scan W σ).elim (fun h => h.2.1.le) (fun h => h.2.1)
  let credit (k : ℕ) : ℕ := if enoughForSuccess W (windowState W σ k) v secondary then 1 else 0
  have inv : ∀ k ≤ stop, (S.filter fun t => t.val < k).card + credit k ≤
      1 + (I.filter fun t => t.val < k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, Nat.zero_add, Nat.add_zero]
      unfold credit
      split <;> omega
    | succ k ih =>
      intro hk
      have hlt : k < qs.length := Nat.lt_of_succ_le (hk.trans hstop)
      let t : Fin qs.length := ⟨k, hlt⟩
      have he : EnteredQuery W σ k := ⟨hlt, Nat.lt_of_succ_le hk⟩
      have prev := ih (Nat.le_of_succ_le hk)
      rw [prefix_count_step S hlt, prefix_count_step I hlt]
      by_cases hS : t ∈ S
      · have hs := (Finset.mem_filter.mp hS).2.2
        have ⟨ready, consumed⟩ := success_consumes_readiness sc ha hR hr hf t hs.1 hs.2.1 hs.2.2
        have h₁ : credit k = 1 := if_pos ready
        have h₂ : credit (k + 1) = 0 := if_neg consumed
        rw [h₁] at prev
        rw [if_pos hS, h₂]
        omega
      · rw [if_neg hS]
        by_cases hI : t ∈ I
        · have hc : credit (k + 1) ≤ 1 := by unfold credit; split <;> omega
          rw [if_pos hI]
          omega
        · have hn : ¬ ((qs.get t).2.isSome = !secondary ∧
              IsIncidence (windowState W σ t.val) v (qs.get t) (answer σ (qs.get t))) :=
            fun h => hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, h⟩)
          have hcredit : credit (k + 1) ≤ credit k := by
            by_cases hb : enoughForSuccess W (windowState W σ k) v secondary
            · change (if _ then 1 else 0) ≤ (if _ then 1 else 0)
              rw [if_pos hb]
              split <;> omega
            · have ha' := no_incidence_keeps_blocked sc hR hr hf t hv he secondary hn hb
              change (if _ then 1 else 0) ≤ (if _ then 1 else 0)
              rw [if_neg hb, if_neg ha']
          rw [if_neg hI]
          omega
  have s_all : (S.filter fun t => t.val < stop) = S := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact (Finset.mem_filter.mp ht).2.1.2
  have i_all : (I.filter fun t => t.val < stop) = I := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact (Finset.mem_filter.mp ht).2.1.2
  have h := inv stop le_rfl
  rw [s_all, i_all] at h
  omega

end LuceCycles.TwoPaths.MarkedPaths
