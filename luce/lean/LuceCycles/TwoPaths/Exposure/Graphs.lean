-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Exposure.Sweep

namespace LuceCycles.TwoPaths.Exposure

section RevealedEdges

variable {n : ℕ}

def queryHits (q : WindowQuery n) (i r : Fin n) : Prop :=
  match q.2 with
  | none => r = q.1
  | some u => i = u

theorem reveal_congr (σ : Equiv.Perm (Fin n)) {P Q : Fin n → Fin n → Prop}
    (h : ∀ i, P i (σ i) ↔ Q i (σ i)) :
    revealEdges σ P = revealEdges σ Q := by
  classical
  unfold revealEdges
  congr 1
  funext i
  by_cases hi : P i (σ i)
  · simp [hi, (h i).mp hi]
  · simp [hi, mt (h i).mpr hi]

theorem extend_reveal (σ : Equiv.Perm (Fin n)) (P Q : Fin n → Fin n → Prop) :
    extendGraph (revealEdges σ P) σ Q = revealEdges σ (fun i r => P i r ∨ Q i r) := by
  classical
  unfold extendGraph revealEdges
  congr 1
  funext i
  by_cases hp : P i (σ i) <;> simp [hp]

theorem reveal_query (σ : Equiv.Perm (Fin n)) (G : PartialGraph n) (q : WindowQuery n) :
    revealWindowQuery σ G q = extendGraph G σ (queryHits q) := by
  rcases q with ⟨j, _ | i⟩ <;> rfl

theorem fold_reveal (σ : Equiv.Perm (Fin n)) (P : Fin n → Fin n → Prop)
    (qs : List (WindowQuery n)) :
    qs.foldl (revealWindowQuery σ) (revealEdges σ P) =
      revealEdges σ (fun i r => P i r ∨ ∃ q ∈ qs, queryHits q i r) := by
  induction qs generalizing P with
  | nil => exact reveal_congr σ (by simp)
  | cons q qs ih =>
      rw [List.foldl_cons, reveal_query, extend_reveal, ih]
      apply reveal_congr σ
      intro i
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

theorem reveal_free_row (σ : Equiv.Perm (Fin n)) (P : Fin n → Fin n → Prop) (i : Fin n) :
    FreeLabel (revealEdges σ P) i ↔ ¬ P i (σ i) := by
  classical
  simp [FreeLabel, revealEdges]

theorem reveal_completes (σ : Equiv.Perm (Fin n)) (P : Fin n → Fin n → Prop) :
    σ ∈ completions (revealEdges σ P) := by
  classical
  intro i r h
  change (if P i (σ i) then some (σ i) else none) = some r at h
  split at h
  · simpa only [Option.some.injEq] using h
  · simp at h

theorem free_image_iff {σ : Equiv.Perm (Fin n)} {G : PartialGraph n}
    (hσ : σ ∈ completions G) (i : Fin n) : FreeSlot G (σ i) ↔ FreeLabel G i := by
  constructor
  · intro h
    cases he : G.edge i with
    | none => exact he
    | some r => rw [← hσ i r he] at he; exact (h i he).elim
  · intro h u hu
    have eq : u = i := σ.injective (hσ u (σ i) hu)
    subst u
    simp [FreeLabel] at h
    simp [h] at hu

theorem fibre_allotment {W : WindowData n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fibre W) (i : Fin n) : windowPart W.arr (σ i) = W.rows i :=
  congrFun hσ.2.2 i

/-- An exposed edge is selected by its column or by its row. -/
def columnRevealed (W : WindowData n) (qs : List (WindowQuery n)) (r : Fin n) : Prop :=
  (windowPart W.arr r = 0 ∧ W.s₂ + W.R < index r) ∨ (r, none) ∈ qs

def rowRevealed (W : WindowData n) (qs : List (WindowQuery n)) (i : Fin n) : Prop :=
  (W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i ≤ n - (W.s₂ + W.R)) ∨
    ∃ j, (j, some i) ∈ qs

theorem revealed_by_row_or_column (W : WindowData n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fibre W) (qs : List (WindowQuery n)) :
    qs.foldl (revealWindowQuery σ) (startGraph W σ) =
      revealEdges σ (fun i r => columnRevealed W qs r ∨ rowRevealed W qs i) := by
  unfold startGraph cutGraph
  rw [fold_reveal]
  apply reveal_congr σ
  intro i
  simp only [columnRevealed, rowRevealed, fibre_allotment hσ]
  constructor
  · rintro ((hc | hr) | ⟨⟨j, _ | u⟩, hj, hhit⟩)
    · exact Or.inl (Or.inl hc)
    · exact Or.inr (Or.inl hr)
    · change σ i = j at hhit
      subst j
      exact Or.inl (Or.inr hj)
    · change i = u at hhit
      subst u
      exact Or.inr (Or.inr ⟨j, hj⟩)
  · rintro ((hc | hc) | (hr | ⟨j, hj⟩))
    · exact Or.inl (Or.inl hc)
    · exact Or.inr ⟨(σ i, none), hc, rfl⟩
    · exact Or.inl (Or.inr hr)
    · exact Or.inr ⟨(j, some i), hj, rfl⟩

theorem window_state_reveal (W : WindowData n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fibre W) (t : ℕ) :
    windowState W σ t = revealEdges σ (fun i r =>
      columnRevealed W ((windowQueries W).take t) r ∨
        rowRevealed W ((windowQueries W).take t) i) :=
  revealed_by_row_or_column W hσ _

end RevealedEdges

section CutGraphs

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ}

private theorem cut_column (h : WindowRange W s₁) {j : ℕ}
    (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R) (q : Fin n) :
    columnRevealed W ((windowQueries W).filter (fun v => decide (j < index v.1))) q ↔
      windowPart W.arr q = 0 ∧ j < index q := by
  unfold columnRevealed
  constructor
  · rintro (⟨hpart, hq⟩ | hq)
    · exact ⟨hpart, by omega⟩
    · obtain ⟨hm, hj⟩ := List.mem_filter.mp hq
      exact ⟨primary_part_of_query h hm, of_decide_eq_true hj⟩
  · rintro ⟨hpart, hj⟩
    by_cases htop : W.s₂ + W.R < index q
    · exact Or.inl ⟨hpart, htop⟩
    · exact Or.inr (List.mem_filter.mpr
        ⟨(mem_window_query h (q, none)).mpr ⟨
          ⟨by change W.s₂ - W.R - W.N < index q; omega,
            by change index q ≤ W.s₂ + W.R; omega⟩, trivial⟩,
          decide_eq_true hj⟩)

private theorem cut_row (h : WindowRange W s₁) {j : ℕ}
    (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R) (i : Fin n) :
    rowRevealed W ((windowQueries W).filter (fun v => decide (j < index v.1))) i ↔
      W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i ≤ n - j := by
  unfold rowRevealed
  have hstart := (window_range_bounds h).2.1
  constructor
  · rintro (⟨ha, hr, hd⟩ | ⟨q, hq⟩)
    · exact ⟨ha, hr, by omega⟩
    · obtain ⟨hm, hj⟩ := List.mem_filter.mp hq
      obtain ⟨⟨_, hq⟩, ha, hr, hd⟩ := (mem_window_query h (q, some i)).mp hm
      have hlt : j < index q := of_decide_eq_true hj
      change W.b i = n + 1 - index q at hd
      exact ⟨ha, hr, by omega⟩
  · rintro ⟨ha, hr, hd⟩
    by_cases htop : W.b i ≤ n - (W.s₂ + W.R)
    · exact Or.inl ⟨ha, hr, htop⟩
    · let q : Fin n := ⟨n - W.b i, by omega⟩
      have hq : index q = n + 1 - W.b i := by
        simp only [q, index]
        omega
      apply Or.inr
      refine ⟨q, List.mem_filter.mpr ⟨(mem_window_query h (q, some i)).mpr
        ⟨⟨?_, ?_⟩, ha, hr, ?_⟩, ?_⟩⟩ <;> simp only [hq, decide_eq_true_eq] <;> omega

private theorem cut_graph_of_prefix (h : WindowRange W s₁) {j : ℕ}
    (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fibre W) (qs : List (WindowQuery n))
    (hqs : ∀ q, q ∈ qs ↔ q ∈ (windowQueries W).filter (fun v => decide (j < index v.1))) :
    qs.foldl (revealWindowQuery σ) (startGraph W σ) = cutGraph W.arr j W.b σ := by
  rw [revealed_by_row_or_column W hσ]
  unfold cutGraph
  apply reveal_congr σ
  intro i
  have hc : columnRevealed W qs (σ i) ↔ windowPart W.arr (σ i) = 0 ∧ j < index (σ i) := by
    simpa only [columnRevealed, hqs] using cut_column h hlo hhi (σ i)
  have hr : rowRevealed W qs i ↔ W.arr = .fastLast ∧ W.rows i = 1 ∧ W.b i ≤ n - j := by
    simpa only [rowRevealed, hqs] using cut_row h hlo hhi i
  exact or_congr hc (by simpa only [fibre_allotment hσ] using hr)

theorem state_at_cut (h : WindowRange W s₁) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fibre W)
    {j : ℕ} (hlo : W.s₂ - W.R - W.N ≤ j) (hhi : j ≤ W.s₂ + W.R) :
    windowState W σ (cutDepth (windowQueries W) j) = cutGraph W.arr j W.b σ := by
  unfold windowState stateAt
  rw [take_cutDepth]
  exact cut_graph_of_prefix h hlo hhi hσ _ (fun _ => Iff.rfl)

private theorem prefix_primary (h : WindowRange W s₁) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fibre W) (t : Fin (windowQueries W).length)
    (hprimary : ((windowQueries W).get t).2 = none) :
    windowState W σ t.val = cutGraph W.arr (index ((windowQueries W).get t).1) W.b σ := by
  let q := (windowQueries W).get t
  have hq : q ∈ windowQueries W := List.get_mem ..
  have hj := ((mem_window_query h q).mp hq).1
  unfold windowState stateAt
  apply cut_graph_of_prefix h hj.1.le hj.2 hσ
  intro v
  rw [mem_prefix_before_query, List.mem_filter]
  change q.2 = none at hprimary
  change v ∈ windowQueries W ∧ queryPrecedes v q ↔ _
  unfold queryPrecedes
  rw [hprimary]
  cases v.2 <;> simp [q]

private theorem before_secondary_mem (W : WindowData n)
    (t : Fin (windowQueries W).length) (j i : Fin n)
    (hq : (windowQueries W).get t = (j, some i)) (v : WindowQuery n) :
    v ∈ (windowQueries W).take t.val ↔
      v ∈ (windowQueries W).filter (fun q => decide (index j < index q.1)) ∨
      (v ∈ windowQueries W ∧ v.1 = j ∧
        match v.2 with | none => True | some k => k < i) := by
  rw [mem_prefix_before_query, hq]
  unfold queryPrecedes
  cases v.2 <;> simp only [List.mem_filter, decide_eq_true_eq, ← and_or_left]

private theorem secondary_columns (W : WindowData n) (qs above : List (WindowQuery n))
    (j r : Fin n) (hj : (j, none) ∈ windowQueries W)
    (hmem : (r, none) ∈ qs ↔ (r, none) ∈ above ∨ ((r, none) ∈ windowQueries W ∧ r = j)) :
    columnRevealed W qs r ↔ columnRevealed W above r ∨ r = j := by
  unfold columnRevealed
  rw [hmem]
  constructor
  · rintro (hf | hb | ⟨_, he⟩)
    · exact Or.inl (Or.inl hf)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr he
  · rintro ((hf | hb) | he)
    · exact Or.inl hf
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨he.symm ▸ hj, he⟩)

private theorem secondary_rows (h : WindowRange W s₁) (qs above : List (WindowQuery n))
    (j i u : Fin n) (ha : W.arr = .fastLast)
    (hj : W.s₂ - W.R - W.N < index j ∧ index j ≤ W.s₂ + W.R)
    (hmem : ∀ k : Fin n, (k, some u) ∈ qs ↔ (k, some u) ∈ above ∨
      ((k, some u) ∈ windowQueries W ∧ k = j ∧ u < i)) :
    rowRevealed W qs u ↔ rowRevealed W above u ∨
      (W.rows u = 1 ∧ W.b u = n + 1 - index j ∧ u < i) := by
  unfold rowRevealed
  constructor
  · rintro (hstart | ⟨k, hk⟩)
    · exact Or.inl (Or.inl hstart)
    · rcases (hmem k).mp hk with hbefore | ⟨hquery, hkj, hlt⟩
      · exact Or.inl (Or.inr ⟨k, hbefore⟩)
      · have hquery' : (j, some u) ∈ windowQueries W := hkj ▸ hquery
        obtain ⟨_, _, hrow, hdead⟩ := (mem_window_query h (j, some u)).mp hquery'
        exact Or.inr ⟨hrow, hdead, hlt⟩
  · rintro ((hstart | ⟨k, hk⟩) | ⟨hrow, hdead, hlt⟩)
    · exact Or.inl hstart
    · exact Or.inr ⟨k, (hmem k).mpr (Or.inl hk)⟩
    · exact Or.inr ⟨j, (hmem j).mpr (Or.inr
        ⟨(mem_window_query h (j, some u)).mpr ⟨hj, ha, hrow, hdead⟩, rfl, hlt⟩)⟩

private theorem secondary_keep_iff (h : WindowRange W s₁)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fibre W)
    (t : Fin (windowQueries W).length) (j i : Fin n)
    (hq : (windowQueries W).get t = (j, some i)) (u : Fin n) :
    (columnRevealed W ((windowQueries W).take t.val) (σ u) ∨
      rowRevealed W ((windowQueries W).take t.val) u) ↔
    ((windowPart .fastLast (σ u) = 0 ∧ index j < index (σ u) ∨
      .fastLast = Arrangement.fastLast ∧ windowPart .fastLast (σ u) = 1 ∧ W.b u ≤ n - index j) ∨
      ((σ u) = j ∨ (windowPart .fastLast (σ u) = 1 ∧ W.b u = n + 1 - index j ∧ u < i))) := by
  let r := σ u
  let above := (windowQueries W).filter (fun q => decide (index j < index q.1))
  let qs := (windowQueries W).take t.val
  have hm : (j, some i) ∈ windowQueries W := hq ▸ List.get_mem (l := windowQueries W) t
  obtain ⟨hj, ha, _, _⟩ := (mem_window_query h (j, some i)).mp hm
  have hprimary : (j, none) ∈ windowQueries W :=
    (mem_window_query h (j, none)).mpr ⟨hj, trivial⟩
  have hc : columnRevealed W qs r ↔ columnRevealed W above r ∨ r = j :=
    secondary_columns W qs above j r hprimary (by
      simpa only [and_true] using before_secondary_mem W t j i hq (r, none))
  have hr : rowRevealed W qs u ↔ rowRevealed W above u ∨
      (W.rows u = 1 ∧ W.b u = n + 1 - index j ∧ u < i) :=
    secondary_rows h qs above j i u ha hj (fun k => before_secondary_mem W t j i hq (k, some u))
  have hcutc : columnRevealed W above r ↔ windowPart W.arr r = 0 ∧ index j < index r :=
    cut_column h hj.1.le hj.2 r
  have hcutr : rowRevealed W above u ↔
      W.arr = .fastLast ∧ W.rows u = 1 ∧ W.b u ≤ n - index j :=
    cut_row h hj.1.le hj.2 u
  have hrows : windowPart .fastLast r = W.rows u := ha ▸ fibre_allotment hσ u
  have hpart : windowPart W.arr r = windowPart .fastLast r := congrArg (fun a => windowPart a r) ha
  have hcutc' : columnRevealed W above r ↔ windowPart .fastLast r = 0 ∧ index j < index r :=
    hcutc.trans (by rw [hpart])
  have hcutr' : rowRevealed W above u ↔
      Arrangement.fastLast = .fastLast ∧ windowPart .fastLast r = 1 ∧ W.b u ≤ n - index j :=
    hcutr.trans (by rw [ha, hrows])
  let C := windowPart .fastLast r = 0 ∧ index j < index r
  let D := Arrangement.fastLast = .fastLast ∧ windowPart .fastLast r = 1 ∧ W.b u ≤ n - index j
  let P := windowPart .fastLast r = 1 ∧ W.b u = n + 1 - index j ∧ u < i
  have hp : (W.rows u = 1 ∧ W.b u = n + 1 - index j ∧ u < i) ↔ P := by
    unfold P
    rw [hrows]
  have hf : (columnRevealed W qs r ∨ rowRevealed W qs u) ↔
      (C ∨ r = j) ∨ (D ∨ P) :=
    or_congr (hc.trans (or_congr hcutc' Iff.rfl)) (hr.trans (or_congr hcutr' hp))
  change (columnRevealed W qs r ∨ rowRevealed W qs u) ↔ (C ∨ D) ∨ (r = j ∨ P)
  exact hf.trans (by
    constructor
    · rintro ((hC | hR) | (hD | hP))
      · exact Or.inl (Or.inl hC)
      · exact Or.inr (Or.inl hR)
      · exact Or.inl (Or.inr hD)
      · exact Or.inr (Or.inr hP)
    · rintro ((hC | hD) | (hR | hP))
      · exact Or.inl (Or.inl hC)
      · exact Or.inr (Or.inl hD)
      · exact Or.inl (Or.inr hR)
      · exact Or.inr (Or.inr hP))

private theorem prefix_secondary (h : WindowRange W s₁) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fibre W) (t : Fin (windowQueries W).length) {i : Fin n}
    (hsecondary : ((windowQueries W).get t).2 = some i) :
    windowState W σ t.val = secondaryGraph ((windowQueries W).get t).1 i W.b σ := by
  let j := ((windowQueries W).get t).1
  have hq : (windowQueries W).get t = (j, some i) := Prod.ext rfl hsecondary
  rw [window_state_reveal W hσ, secondaryGraph, cutGraph, extend_reveal]
  exact reveal_congr σ (secondary_keep_iff h hσ t j i hq)

/-- The window schedule reproduces the cut and within-batch exposures. -/
theorem scheduled_graphs : ScheduleConsistency := by
  intro n W s₁ σ _ h hσ
  refine ⟨fun _ hj₁ hj₂ => state_at_cut h hσ hj₁ hj₂, ?_, ?_⟩
  · let j := W.s₂ - W.R - W.N
    have eq : (windowQueries W).filter (fun q => decide (j < index q.1)) = windowQueries W :=
      List.filter_eq_self.mpr fun q hq => decide_eq_true (((mem_window_query h q).mp hq).1.1)
    have hg := state_at_cut h hσ (j := j) le_rfl (by dsimp [j]; omega)
    simpa only [cutDepth, eq] using hg
  · intro t
    let q := (windowQueries W).get t
    let j := q.1
    let H := windowState W σ t.val
    have hq : q ∈ windowQueries W := List.get_mem ..
    have hp := primary_part_of_query h hq
    have hj := index_le_size j
    have hm := ((mem_window_query h q).mp hq).2
    change match q.2 with
      | none =>
        H = cutGraph W.arr (index j) W.b σ ∧ windowPart W.arr j = 0 ∧
          FreeSlot H j ∧ (∀ r, windowPart W.arr r = 0 → FreeSlot H r → index r ≤ index j) ∧
          FreeLabel H (answer σ q)
      | some i =>
        W.arr = .fastLast ∧ H = secondaryGraph j i W.b σ ∧ W.rows i = 1 ∧
          W.b i = n + 1 - index j ∧ FreeLabel H i ∧
          (∀ u, W.rows u = 1 → FreeLabel H u → W.b i ≤ W.b u) ∧ FreeSlot H (answer σ q)
    cases he : q.2 with
    | none =>
        have hg : H = cutGraph W.arr (index j) W.b σ := prefix_primary h hσ t he
        have hc : σ ∈ completions H := hg.symm ▸ reveal_completes σ _
        have hf : FreeLabel H (σ.symm j) := by
          rw [hg, cutGraph, reveal_free_row, Equiv.apply_symm_apply]
          rw [show windowPart W.arr j = 0 from hp]
          simp
        have hs := (free_image_iff hc (σ.symm j)).mpr hf
        rw [Equiv.apply_symm_apply] at hs
        refine ⟨hg, hp, hs, ?_, by simpa [answer, he, j] using hf⟩
        intro r hr ht
        have hu := (free_image_iff hc (σ.symm r)).mp (by simpa using ht)
        rw [hg, cutGraph, reveal_free_row, Equiv.apply_symm_apply] at hu
        exact Nat.le_of_not_lt (fun hn => hu (Or.inl ⟨hr, hn⟩))
    | some i =>
        rw [he] at hm
        obtain ⟨ha, hi, hd⟩ := hm
        change W.b i = n + 1 - index j at hd
        have hg : H = secondaryGraph j i W.b σ := prefix_secondary h hσ t he
        have heq : H = revealEdges σ (fun u r =>
            (windowPart .fastLast r = 0 ∧ index j < index r ∨
              .fastLast = Arrangement.fastLast ∧ windowPart .fastLast r = 1 ∧ W.b u ≤ n - index j) ∨
            (r = j ∨ (windowPart .fastLast r = 1 ∧ W.b u = n + 1 - index j ∧ u < i))) := by
          rw [hg, secondaryGraph, cutGraph, extend_reveal]
        have hp' : windowPart .fastLast j = 0 := ha ▸ hp
        have ho u : windowPart .fastLast (σ u) = W.rows u := ha ▸ fibre_allotment hσ u
        have hne : σ i ≠ j := by
          intro hh
          have := ho i
          rw [hh, hp', hi] at this
          omega
        have hf : FreeLabel H i := by
          rw [heq, reveal_free_row, ho, hi, hd]
          simp [hne, show ¬ n + 1 - index j ≤ n - index j by omega]
        have hc : σ ∈ completions H := heq.symm ▸ reveal_completes σ _
        refine ⟨ha, hg, hi, hd, hf, ?_, by simpa [answer, he] using (free_image_iff hc i).mpr hf⟩
        intro u hu hfree
        rw [heq, reveal_free_row, ho, hu] at hfree
        apply Nat.le_of_not_lt
        intro hlt
        exact hfree (Or.inl (Or.inr ⟨rfl, rfl, by omega⟩))

end CutGraphs

end LuceCycles.TwoPaths.Exposure
