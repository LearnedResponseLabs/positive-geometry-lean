-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Exposure.Stops

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LuceCycles.TwoPaths.Exposure

private theorem uniform_answers {Ω A : Type*} [Fintype Ω] [Fintype A] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Set Ω} {C : Set A} {f : Ω → A} (hS : S.Nonempty)
    (hsupp : MapsTo f S C)
    (hm : ∀ a ∈ C, ∀ b ∈ C, chance (uniformOn S) {x | f x = a} =
      chance (uniformOn S) {x | f x = b}) (E : Set A) :
    chance (uniformOn S) {x | f x ∈ E} = ((C ∩ E).ncard : ℝ) / C.ncard := by
  classical
  obtain ⟨x, hx⟩ := hS
  letI := isProbabilityMeasure_uniformOn S.toFinite (show S.Nonempty from ⟨x, hx⟩)
  let m := chance (uniformOn S) {y | f y = f x}
  have hdecomp (D : Set A) :
      chance (uniformOn S) {y | f y ∈ D} = ((C ∩ D).ncard : ℝ) * m := by
    letI := (C ∩ D).toFinite.fintype
    let F : (C ∩ D : Set A) → Set Ω := fun a => {y | f y = a.val}
    have hu : chance (uniformOn S) {y | f y ∈ D} = chance (uniformOn S) (⋃ a, F a) := by
      apply Tier2.chance_eq_on_support (Tier2.uniform_supported S)
      intro y hy
      constructor
      · intro hd
        exact mem_iUnion.mpr ⟨⟨f y, hsupp hy, hd⟩, rfl⟩
      · intro he
        obtain ⟨a, ha⟩ := mem_iUnion.mp he
        change f y = a.val at ha
        change f y ∈ D
        rw [ha]
        exact a.property.2
    have hd : Pairwise (fun a b => Disjoint (F a) (F b)) := by
      intro a b hab
      exact disjoint_left.mpr fun y (ha : f y = a.val) (hb : f y = b.val) =>
        hab (Subtype.ext (ha.symm.trans hb))
    rw [hu]
    change (uniformOn S).real (⋃ a, F a) = _
    rw [measureReal_iUnion_fintype hd (fun _ => MeasurableSet.of_discrete)]
    have hF (a : (C ∩ D : Set A)) : (uniformOn S).real (F a) = m :=
      hm a.val a.property.1 (f x) (hsupp hx)
    simp only [hF, Finset.sum_const, Finset.card_univ, fintypeCard_eq_ncard, nsmul_eq_mul]
  have hall := hdecomp univ
  simp only [mem_univ, setOf_true, inter_univ, chance, probReal_univ] at hall
  rw [hdecomp]
  have hC : (C.ncard : ℝ) ≠ 0 := by exact_mod_cast ncard_ne_zero_of_mem (hsupp hx)
  rw [show m = (1 : ℝ) / C.ncard from by
    apply (eq_div_iff hC).mpr
    simpa only [mul_comm] using hall.symm, mul_one_div]

private theorem swap_rows_admissible {n : ℕ} {b part rows : Fin n → ℕ}
    {G : PartialGraph n} {π : Perm (Fin n)} (hπ : π ∈ deadlineCompletions b part rows G)
    {u v : Fin n} (hu : FreeLabel G u) (hv : FreeLabel G v) (hrow : rows u = rows v)
    (hud : index (π v) ≤ b u) (hvd : index (π u) ≤ b v) :
    π * swap u v ∈ deadlineCompletions b part rows G := by
  obtain ⟨hG, hdead, hpart⟩ := hπ
  refine ⟨?_, ?_, ?_⟩
  · intro i r hi
    have hne₁ : i ≠ u := by rintro rfl; rw [hu] at hi; cases hi
    have hne₂ : i ≠ v := by rintro rfl; rw [hv] at hi; cases hi
    simpa only [mul_apply, swap_apply_of_ne_of_ne hne₁ hne₂] using hG i r hi
  · intro i
    by_cases h₁ : i = u
    · simpa [h₁, mul_apply] using hud
    by_cases h₂ : i = v
    · simpa [h₂, mul_apply] using hvd
    simpa only [mul_apply, swap_apply_of_ne_of_ne h₁ h₂] using hdead i
  · funext i
    by_cases h₁ : i = u
    · simpa [allottedPart, h₁, mul_apply] using (congrFun hpart v).trans hrow.symm
    by_cases h₂ : i = v
    · simpa [allottedPart, h₂, mul_apply] using (congrFun hpart u).trans hrow
    simpa only [allottedPart, Function.comp_apply, mul_apply, swap_apply_of_ne_of_ne h₁ h₂]
      using congrFun hpart i

private theorem uniform_fibres_by_swap {Ω A : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {S : Set Ω} {f : Ω → A} {a b : A} {g : Ω → Ω}
    (hinv : Function.Involutive g) (hS : MapsTo g S S)
    (hab : ∀ x, f x = a → f (g x) = b) (hba : ∀ x, f x = b → f (g x) = a) :
    chance (uniformOn S) {x | f x = a} = chance (uniformOn S) {x | f x = b} := by
  apply Tier2.chance_uniform_bijOn (f := g)
  exact ⟨fun x hx => ⟨hS hx.1, hab x hx.2⟩, hinv.injective.injOn,
    fun x hx => ⟨g x, ⟨hS hx.1, hba x hx.2⟩, hinv x⟩⟩

private theorem primary_exchange {n : ℕ} (b part rows : Fin n → ℕ) (G : PartialGraph n)
    (j : Fin n) (hp : part j = 0) (hf : FreeSlot G j)
    (htop : ∀ r, part r = 0 → FreeSlot G r → index r ≤ index j)
    (hS : (deadlineCompletions b part rows G).Nonempty) (E : Set (Fin n)) :
    chance (uniformOn (deadlineCompletions b part rows G)) {π | π.symm j ∈ E} =
      ((eligibleRows b rows G 0 (index j) ∩ E).ncard : ℝ) /
        (eligibleRows b rows G 0 (index j)).ncard := by
  apply uniform_answers hS
  · intro π hπ
    have hpart : part (π (π.symm j)) = rows (π.symm j) := congrFun hπ.2.2 _
    have hd := hπ.2.1 (π.symm j)
    rw [π.apply_symm_apply] at hpart hd
    exact ⟨hpart.symm.trans hp,
      (free_image_iff hπ.1 _).mp (by simpa using hf), hd⟩
  · intro u hu v hv
    change rows u = 0 ∧ FreeLabel G u ∧ index j ≤ b u at hu
    change rows v = 0 ∧ FreeLabel G v ∧ index j ≤ b v at hv
    let g : Perm (Fin n) → Perm (Fin n) := fun π => π * swap u v
    have hg : Function.Involutive g := fun π => by simp [g, mul_assoc]
    apply uniform_fibres_by_swap hg
    · intro π hπ
      have hpart (a : Fin n) : part (π a) = rows a := congrFun hπ.2.2 a
      have hlim (a : Fin n) (ha : rows a = 0) (hf' : FreeLabel G a) :
          index (π a) ≤ index j :=
        htop _ ((hpart a).trans ha) ((free_image_iff hπ.1 a).mpr hf')
      exact swap_rows_admissible hπ hu.2.1 hv.2.1 (hu.1.trans hv.1.symm)
        ((hlim v hv.1 hv.2.1).trans hu.2.2) ((hlim u hu.1 hu.2.1).trans hv.2.2)
    · intro π h
      apply (g π).injective
      change (g π) ((g π).symm j) = π (swap u v v)
      rw [Equiv.apply_symm_apply, swap_apply_right, ← h, Equiv.apply_symm_apply]
    · intro π h
      apply (g π).injective
      change (g π) ((g π).symm j) = π (swap u v u)
      rw [Equiv.apply_symm_apply, swap_apply_left, ← h, Equiv.apply_symm_apply]

private theorem secondary_exchange {n : ℕ} (b part rows : Fin n → ℕ) (G : PartialGraph n)
    (i : Fin n) (hr : rows i = 1) (hf : FreeLabel G i)
    (hfirst : ∀ u, rows u = 1 → FreeLabel G u → b i ≤ b u)
    (hS : (deadlineCompletions b part rows G).Nonempty) (E : Set (Fin n)) :
    chance (uniformOn (deadlineCompletions b part rows G)) {π | π i ∈ E} =
      ((eligibleRanks part G 1 (b i) ∩ E).ncard : ℝ) / (eligibleRanks part G 1 (b i)).ncard := by
  apply uniform_answers hS
  · intro π hπ
    exact ⟨(congrFun hπ.2.2 i).trans hr, (free_image_iff hπ.1 i).mpr hf, hπ.2.1 i⟩
  · intro a ha c hc
    change part a = 1 ∧ FreeSlot G a ∧ index a ≤ b i at ha
    change part c = 1 ∧ FreeSlot G c ∧ index c ≤ b i at hc
    let g : Perm (Fin n) → Perm (Fin n) := fun π => swap a c * π
    have hg : Function.Involutive g := fun π => by simp [g, ← mul_assoc]
    apply uniform_fibres_by_swap hg
    · intro π hπ
      let u := π.symm a
      let v := π.symm c
      have hua : π u = a := π.apply_symm_apply _
      have hvc : π v = c := π.apply_symm_apply _
      have hu : FreeLabel G u := (free_image_iff hπ.1 u).mp (hua.symm ▸ ha.2.1)
      have hv : FreeLabel G v := (free_image_iff hπ.1 v).mp (hvc.symm ▸ hc.2.1)
      have hru : rows u = 1 := by
        have hp : part (π u) = rows u := congrFun hπ.2.2 u
        rw [hua, ha.1] at hp
        exact hp.symm
      have hrv : rows v = 1 := by
        have hp : part (π v) = rows v := congrFun hπ.2.2 v
        rw [hvc, hc.1] at hp
        exact hp.symm
      have he : g π = π * swap u v := by
        apply Equiv.ext
        intro z
        simpa [g, mul_apply, hua, hvc] using π.injective.swap_apply u v z
      rw [he]
      apply swap_rows_admissible hπ hu hv (hru.trans hrv.symm)
      · rw [hvc]
        exact hc.2.2.trans (hfirst u hru hu)
      · rw [hua]
        exact ha.2.2.trans (hfirst v hrv hv)
    · intro π h
      simp [g, mul_apply, h]
    · intro π h
      simp [g, mul_apply, h]

/-- At a query, the owner or rank is uniform among the eligible answers. -/
theorem uniform_window_queries : QueryUniformity := by
  intro n W s₁ σ t hR hrange hσ
  dsimp only
  let H := windowState W σ t.val
  let q := (windowQueries W).get t
  let S := deadlineCompletions W.b (windowPart W.arr) W.rows H
  have hS : S.Nonempty := ⟨σ, window_state_completes hσ t.val, hσ.2⟩
  have hq := (scheduled_graphs W s₁ σ hR hrange hσ).2.2 t
  change (match q.2 with
    | none => H = cutGraph W.arr (index q.1) W.b σ ∧ windowPart W.arr q.1 = 0 ∧
        FreeSlot H q.1 ∧ (∀ r, windowPart W.arr r = 0 → FreeSlot H r → index r ≤ index q.1) ∧
        FreeLabel H (answer σ q)
    | some i => W.arr = .fastLast ∧ H = secondaryGraph q.1 i W.b σ ∧ W.rows i = 1 ∧
        W.b i = n + 1 - index q.1 ∧ FreeLabel H i ∧
        (∀ u, W.rows u = 1 → FreeLabel H u → W.b i ≤ W.b u) ∧ FreeSlot H (answer σ q)) at hq
  intro E
  change chance (uniformOn S) {π | answer π q ∈ E} =
    ((candidates W H q ∩ E).ncard : ℝ) / (candidates W H q).ncard
  cases he : q.2 with
  | none =>
      rw [he] at hq
      obtain ⟨_, hp, hf, hmax, _⟩ := hq
      simpa only [answer, candidates, he] using
        primary_exchange W.b (windowPart W.arr) W.rows H q.1 hp hf hmax hS E
  | some i =>
      rw [he] at hq
      obtain ⟨_, _, hp, hd, hf, hmin, _⟩ := hq
      simpa only [answer, candidates, he, hd] using
        secondary_exchange W.b (windowPart W.arr) W.rows H i hp hf hmin hS E

private theorem upper_answer_ratio {w C a k : ℝ} (hw : 0 < w)
    (hC : (19 / 20 : ℝ) * w ≤ C) (ha : 0 ≤ a) (hak : a ≤ k) :
    a / C ≤ 20 * k / (19 * w) := by
  have hpos : 0 < (19 / 20 : ℝ) * w := by positivity
  have hCpos : 0 < C := hpos.trans_le hC
  calc
    _ ≤ a / ((19 / 20 : ℝ) * w) := div_le_div_of_nonneg_left ha hpos hC
    _ ≤ k / ((19 / 20 : ℝ) * w) := div_le_div_of_nonneg_right hak hpos.le
    _ = _ := by field_simp

/-- One specified answer has probability at most the reciprocal of the lower count. -/
theorem specified_answer_mass : SpecifiedAnswerBound := by
  intro n W s₁ σ t hR hw hrange hσ hentered
  dsimp only
  let H := windowState W σ t.val
  let q := (windowQueries W).get t
  let C := candidates W H q
  intro a
  have hg := (entered_query_guard t hentered).1.1
  have hu := uniform_window_queries W s₁ σ t hR hrange hσ ({a} : Set (Fin n))
  change chance (uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H))
    {π | answer π q = a} = ((C ∩ {a}).ncard : ℝ) / C.ncard at hu
  have hk : (C ∩ {a}).ncard ≤ 1 := by
    simpa only [ncard_singleton] using ncard_le_ncard
      (inter_subset_right : C ∩ {a} ⊆ {a})
  rw [hu]
  have hb : ((C ∩ {a}).ncard : ℝ) / C.ncard ≤ 20 / (19 * W.w) := by
    have hk' : ((C ∩ {a}).ncard : ℝ) ≤ 1 := by exact_mod_cast hk
    simpa only [mul_one] using upper_answer_ratio hw hg (Nat.cast_nonneg _) hk'
  refine ⟨hb, hb.trans ?_⟩
  apply (div_le_div_iff₀ (by positivity : 0 < 19 * W.w) hw).mpr
  linarith

/-- The supplied singleton set gives the lower bound at an entered query. -/
theorem singleton_answer_mass : SingletonAnswerBound := by
  intro n W s₁ σ t hR hw hp hrange hσ hentered
  let H := windowState W σ t.val
  let q := (windowQueries W).get t
  let C := candidates W H q
  let A := singletonAnswers W H q
  have hg := entered_query_guard t hentered
  have hlo : (19 / 20 : ℝ) * W.w ≤ (C.ncard : ℝ) := hg.1.1
  have hhi : (C.ncard : ℝ) ≤ (21 / 20 : ℝ) * W.w := hg.1.2
  have ha : W.p₀ * W.w ≤ (A.ncard : ℝ) := hg.2.1
  have he : C ∩ A = A := inter_eq_right.mpr (fun _ hx => hx.1)
  change W.p₀ / 2 ≤ chance (uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H))
    {π | answer π q ∈ A}
  rw [uniform_window_queries W s₁ σ t hR hrange hσ A, he]
  apply (le_div_iff₀ ((show 0 < (19 / 20 : ℝ) * W.w by positivity).trans_le hlo)).mpr
  calc
    _ ≤ W.p₀ / 2 * ((21 / 20 : ℝ) * W.w) :=
      mul_le_mul_of_nonneg_left hhi (by positivity)
    _ ≤ W.p₀ * W.w := by nlinarith [mul_pos hp hw]
    _ ≤ _ := ha

/-- Excluding at most the given number of eligible answers gives the avoidance bound. -/
theorem avoidance_answer_mass : AvoidanceBound := by
  intro n W s₁ σ t hR hw hrange hσ hentered
  dsimp only
  let H := windowState W σ t.val
  let q := (windowQueries W).get t
  let C := candidates W H q
  let S := deadlineCompletions W.b (windowPart W.arr) W.rows H
  letI := isProbabilityMeasure_uniformOn S.toFinite
    (show S.Nonempty from ⟨σ, window_state_completes hσ t.val, hσ.2⟩)
  intro B k hk
  have hlo : (19 / 20 : ℝ) * W.w ≤ (C.ncard : ℝ) := (entered_query_guard t hentered).1.1
  change (B ∩ C).ncard ≤ k at hk
  have hu := uniform_window_queries W s₁ σ t hR hrange hσ B
  change chance (uniformOn S) {π | answer π q ∈ B} = ((C ∩ B).ncard : ℝ) / C.ncard at hu
  have hc : ((C ∩ B).ncard : ℝ) ≤ k := by
    rw [inter_comm]
    exact_mod_cast hk
  have hb := upper_answer_ratio hw hlo (Nat.cast_nonneg (C ∩ B).ncard) hc
  have he := probReal_compl_eq_one_sub (μ := uniformOn S)
    (s := {π | answer π q ∈ B}) MeasurableSet.of_discrete
  change chance (uniformOn S) {π | answer π q ∉ B} =
    1 - chance (uniformOn S) {π | answer π q ∈ B} at he
  change 1 - 20 * k / (19 * W.w) ≤ chance (uniformOn S) {π | answer π q ∉ B}
  rw [he, hu]
  exact sub_le_sub_left hb _

end LuceCycles.TwoPaths.Exposure
