-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.OpportunityMass
import LuceCycles.TwoPaths.ExceptionalEvents.WindowGeometry

open Equiv MeasureTheory ProbabilityTheory Set
open scoped BigOperators
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ} {σ : Perm (Fin n)}

private theorem incidence_answer_mass (hR : 0 < W.R) (hw : 0 < W.w) (hr : WindowRange W s₁)
    (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length) (he : EnteredQuery W σ t.val)
    (v : Fin n) :
    let G := windowState W σ t.val
    let q := (windowQueries W).get t
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows G)
    chance ν {π | IsIncidence G v q (answer π q)} ≤ 2 / W.w := by
  intro G q ν
  let endpoint := match q.2 with
    | none => openHead G v
    | some _ => openTail G v
  have eq : {π | IsIncidence G v q (answer π q)} = {π | endpoint = some (answer π q)} := by
    cases hq : q.2 <;> simp [IsIncidence, endpoint, hq]
  rw [eq]
  cases h : endpoint with
  | none =>
    have hempty : {π | none = some (answer π q)} = ∅ := by simp
    rw [hempty]
    simp only [chance, measureReal_empty]
    positivity
  | some a =>
    have heq : {π | some a = some (answer π q)} = {π | answer π q = a} := by
      ext π
      simp [eq_comm]
    rw [heq]
    exact (specified_answer_bound W s₁ σ t hR hw hr hf he a).2

private theorem merger_mass_le_opportunities (hR : 0 < W.R) (hw : 0 < W.w)
    (hr : WindowRange W s₁) :
    chance (fibreLaw W) (MergerStop W) ≤
      (2 / W.w) * (fibreMean W (fun σ => (D W σ W.mark₁ : ℝ)) +
        fibreMean W (fun σ => (D W σ W.mark₂ : ℝ))) := by
  classical
  let μ := fibreLaw W
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (uniformOn (fibre W)))
  let E (v u : Fin n) (t : Fin (windowQueries W).length) :=
    enteredOpportunity W (fun G q => IsDeterministicQuery G v q) t ∩
      opportunityAnswer W (fun G q a => IsIncidence G u q a) t
  have hcover : MergerStop W ∩ fibre W ⊆
      (⋃ t, E W.mark₁ W.mark₂ t) ∪ (⋃ t, E W.mark₂ W.mark₁ t) := by
    rintro σ ⟨hm, hf⟩
    obtain ⟨t, he, ht⟩ := merger_entered hm
    rcases merger_needs_opportunity_given schedule_consistency W s₁ σ t hR hr hf he ht with h | h
    · exact Or.inl (mem_iUnion.mpr ⟨t, ⟨hf, he, h.1⟩, h.2⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨t, ⟨hf, he, h.1⟩, h.2⟩)
  have hsum (v u : Fin n) :
      (∑ t, chance μ (E v u t)) ≤ (2 / W.w) * fibreMean W (fun σ => (D W σ v : ℝ)) := by
    have hb := (opportunity_masses hR hr (fun G q => IsDeterministicQuery G v q)
      (fun G q a => IsIncidence G u q a) (2 / W.w)).2
      (fun t σ hσ => incidence_answer_mass hR hw hr hσ.1 t hσ.2.1 u)
    exact hb.trans_eq (congrArg ((2 / W.w) * ·) (sum_opportunity_chances W _))
  calc
    _ ≤ chance μ ((⋃ t, E W.mark₁ W.mark₂ t) ∪ (⋃ t, E W.mark₂ W.mark₁ t)) :=
      chance_le_on_support (uniform_supported (fibre W)) hcover
    _ ≤ chance μ (⋃ t, E W.mark₁ W.mark₂ t) + chance μ (⋃ t, E W.mark₂ W.mark₁ t) :=
      measureReal_union_le _ _
    _ ≤ (∑ t, chance μ (E W.mark₁ W.mark₂ t)) + (∑ t, chance μ (E W.mark₂ W.mark₁ t)) :=
      add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hsum _ _) (hsum _ _)

private theorem singleton_success_mass (hR : 0 < W.R) (hw : 0 < W.w) (hp : 0 < W.p₀)
    (hr : WindowRange W s₁) (v : Fin n) :
    W.p₀ / 2 * fibreMean W (fun σ => (D W σ v : ℝ)) ≤
      fibreMean W (fun σ => (countEntered W σ (fun G q =>
        IsDeterministicQuery G v q ∧ answer σ q ∈ singletonAnswers W G q) : ℝ)) := by
  let P := fun G q => IsDeterministicQuery G v q
  let A := fun G q a => a ∈ singletonAnswers W G q
  have h := (opportunity_masses hR hr P A (W.p₀ / 2)).1
    (fun t σ hs => singleton_answer_bound W s₁ σ t hR hw hp hr hs.1 hs.2.1)
  rwa [sum_opportunity_chances, sum_opportunity_answers] at h

private theorem count_by_query_kind (W : WindowData n) (σ : Perm (Fin n))
    (P : PartialGraph n → WindowQuery n → Prop) :
    countEntered W σ P =
      countEntered W σ (fun G q => q.2.isSome = false ∧ P G q) +
        countEntered W σ (fun G q => q.2.isSome = true ∧ P G q) := by
  classical
  let T := Finset.univ.filter fun t : Fin (windowQueries W).length =>
    EnteredQuery W σ t.val ∧ P (stateAt σ (startGraph W σ) (windowQueries W) t.val)
      ((windowQueries W).get t)
  let secondary (t : Fin (windowQueries W).length) := ((windowQueries W).get t).2.isSome
  have hcount (b : Bool) :
      countEntered W σ (fun G q => q.2.isSome = b ∧ P G q) =
        (T.filter fun t => secondary t = b).card := by
    unfold countEntered
    congr 1
    ext t
    simp only [T, secondary, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have he : (T.filter fun t => ¬ secondary t = true) = T.filter fun t => secondary t = false := by
    ext t
    simp
  change T.card = _
  rw [hcount, hcount, add_comm, ← he]
  exact (Finset.card_filter_add_card_filter_not (s := T) (fun t => secondary t = true)).symm

private theorem fast_first_success_eq (ha : W.arr = .fastFirst) (v : Fin n) :
    countEntered W σ (fun G q =>
      IsDeterministicQuery G v q ∧ answer σ q ∈ singletonAnswers W G q) = jumpCount W σ v := by
  classical
  unfold countEntered jumpCount
  congr 1
  ext t
  let q := (windowQueries W).get t
  let G := windowState W σ t.val
  have hq : q.2 = none := by
    cases e : q.2 with
    | none => rfl
    | some i =>
      have h := (window_secondary_data (List.get_mem _ t) e).1
      rw [ha] at h
      cases h
  have hdet : IsDeterministicQuery G v q ↔ IsTailQuery G v q := by
    constructor
    · rintro (h | ⟨i, hi, _⟩)
      · exact h
      · rw [hq] at hi
        cases hi
    · exact Or.inl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (EnteredQuery W σ t.val ∧ IsDeterministicQuery G v q ∧
      answer σ q ∈ singletonAnswers W G q) ↔ _
  exact and_congr Iff.rfl (and_congr hdet Iff.rfl)

private theorem entered_schedule_pass {t : ℕ} (h : EnteredQuery W σ t) : SchedulePass W := by
  classical
  have hzero := survives_local (Nat.zero_le _) (survives_mono (Nat.zero_le _) (entered_survives h))
  have hi : initialStop W (startGraph W σ) = none := by
    cases e : initialStop W (startGraph W σ) with
    | none => rfl
    | some k => simp [stopAtDepth, e] at hzero
  unfold initialStop at hi
  split at hi
  · cases hi
  · split at hi
    · cases hi
    · split at hi
      · cases hi
      · exact not_not.mp (by assumption)

private theorem guarded_schedule_length (ha : W.arr = .fastLast) (hw : 0 < W.w)
    (hr : WindowRange W s₁) (hpass : SchedulePass W) :
    ((windowQueries W).length : ℝ) ≤
      2 * (W.N + 2 * W.R : ℕ) + (⌈2 * W.w⌉₊ : ℕ) + 1 := by
  classical
  let H := W.N + 2 * W.R
  let qs := windowQueries W
  let primary := qs.filter fun q => !q.2.isSome
  let secondary := qs.filter fun q => q.2.isSome
  have hlo : W.s₂ - W.R - W.N + H = W.s₂ + W.R := Exposure.window_sub_add hr
  have hprimary : primary.length ≤ H := by
    rw [← List.toFinset_card_of_nodup ((window_queries_nodup W).filter _ : primary.Nodup)]
    have h := Finset.card_le_card_of_injOn
      (s := primary.toFinset) (t := Finset.Ioc (W.s₂ - W.R - W.N) (W.s₂ + W.R))
      (fun q => index q.1)
      (fun q hq => by
        have hm := (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
        exact Finset.mem_Ioc.mpr ((Exposure.mem_window_query hr q).mp hm).1)
      (by
        intro q hq r hr' he
        have hnone (a : WindowQuery n) (ha : a ∈ primary.toFinset) : a.2 = none := by
          have hm : (!a.2.isSome) = true := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
          cases e : a.2 <;> simp_all
        exact Prod.ext (window_index_injective he) ((hnone q hq).trans (hnone r hr').symm))
    rw [Nat.card_Ioc, ← hlo, Nat.add_sub_cancel_left] at h
    exact h
  have hsecondary : secondary.length ≤ ⌈(H : ℝ) + 2 * W.w⌉₊ :=
    hpass.resolve_left (by simp [ha])
  have hpred : (fun a : WindowQuery n => decide (¬ a.2.isSome = true)) =
      fun a => !a.2.isSome := by
    funext a
    cases a.2 <;> rfl
  have hsum : qs.length = secondary.length + primary.length := by
    simpa only [List.countP_eq_length_filter, hpred] using
      List.length_eq_countP_add_countP (fun q : WindowQuery n => q.2.isSome) (l := qs)
  have hp : (primary.length : ℝ) ≤ (H : ℝ) := by exact_mod_cast hprimary
  have hs : (secondary.length : ℝ) ≤ (⌈(H : ℝ) + 2 * W.w⌉₊ : ℝ) := by exact_mod_cast hsecondary
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (H : ℝ) + 2 * W.w by positivity)
  have hwceil := Nat.le_ceil (2 * W.w)
  change (qs.length : ℝ) ≤ 2 * (H : ℝ) + (⌈2 * W.w⌉₊ : ℝ) + 1
  rw [hsum, Nat.cast_add]
  linarith

private theorem entered_count_le (ha : W.arr = .fastLast) (hw : 0 < W.w) (hr : WindowRange W s₁) :
    (countEntered W σ (fun _ _ => True) : ℝ) ≤
      2 * (W.N + 2 * W.R : ℕ) + (⌈2 * W.w⌉₊ : ℕ) + 1 := by
  classical
  by_cases h : ∃ t, EnteredQuery W σ t
  · obtain ⟨t, ht⟩ := h
    have hb : countEntered W σ (fun _ _ => True) ≤ (windowQueries W).length := by
      unfold countEntered
      exact (Finset.card_le_univ _).trans_eq (by simp)
    exact (by exact_mod_cast hb : (_ : ℝ) ≤ _).trans
      (guarded_schedule_length ha hw hr (entered_schedule_pass ht))
  · have hz : countEntered W σ (fun _ _ => True) = 0 := by
      unfold countEntered
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact h ⟨t.val, ht.1⟩
    rw [hz, Nat.cast_zero]
    positivity

private theorem incidence_count_mean (hR : 0 < W.R) (hw : 0 < W.w) (hr : WindowRange W s₁)
    (v : Fin n) :
    fibreMean W (fun σ => (countEntered W σ (fun G q => IsIncidence G v q (answer σ q)) : ℝ)) ≤
      (2 / W.w) * fibreMean W (fun σ => (countEntered W σ (fun _ _ => True) : ℝ)) := by
  let P : PartialGraph n → WindowQuery n → Prop := fun _ _ => True
  let A := fun G q a => IsIncidence G v q a
  have h := (opportunity_masses hR hr P A (2 / W.w)).2
    (fun t σ hs => incidence_answer_mass hR hw hr hs.1 t hs.2.1 v)
  rw [sum_opportunity_chances, sum_opportunity_answers] at h
  simpa [P, A] using h

private theorem successes_le_charged_incidences (ha : W.arr = .fastLast) (hR : 0 < W.R)
    (hr : WindowRange W s₁) (hf : σ ∈ fibre W) {v : Fin n}
    (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n))) :
    countEntered W σ (fun G q => IsDeterministicQuery G v q ∧
      answer σ q ∈ singletonAnswers W G q) ≤
        2 + countEntered W σ (fun G q => IsIncidence G v q (answer σ q)) := by
  have hs := successes_le_incidences_given schedule_consistency W s₁ σ ha hR hr hf v hv
  have hcountP := count_by_query_kind W σ (fun G q =>
    IsDeterministicQuery G v q ∧ answer σ q ∈ singletonAnswers W G q)
  have hcountI := count_by_query_kind W σ (fun G q => IsIncidence G v q (answer σ q))
  change _ = successCount W σ v false + successCount W σ v true at hcountP
  change _ = incidenceCount W σ v false + incidenceCount W σ v true at hcountI
  rw [hcountP, hcountI]
  have hsum := add_le_add (hs false) (hs true)
  simp only [Bool.not_false, Bool.not_true] at hsum
  omega

/-- The explicit merger bound of Steps 3 and 4 (9.8c, 3406–3459). -/
theorem merger_stop_mass (hR : 0 < W.R) (hw : 0 < W.w) (hp : 0 < W.p₀)
    (hr : WindowRange W s₁) (hF : (fibre W).Nonempty) :
    chance (fibreLaw W) (MergerStop W) ≤ mergerBound W.arr W.p₀ W.w W.N W.R := by
  let H : ℝ := (W.N + 2 * W.R : ℕ)
  let B : ℝ := if W.arr = .fastFirst then H / W.w + 2
    else 2 + 2 / W.w * (2 * H + (⌈2 * W.w⌉₊ : ℕ) + 1)
  have hD (v : Fin n) (hv : v ∈ ({W.mark₁, W.mark₂} : Set (Fin n))) :
      fibreMean W (fun σ => (D W σ v : ℝ)) ≤ 2 / W.p₀ * B := by
    have h := singleton_success_mass hR hw hp hr v
    have hb : W.p₀ / 2 * fibreMean W (fun σ => (D W σ v : ℝ)) ≤ B := by
      apply h.trans
      cases ha : W.arr with
      | fastFirst =>
        simp only [B, ha, if_true, fast_first_success_eq (W := W) ha]
        exact fibre_mean_le hF _ _ fun σ hf => jumps_le_given schedule_consistency W s₁ σ ha hR hw hr hf v hv
      | fastLast =>
        simp only [B, if_neg (show W.arr ≠ .fastFirst by simp [ha])]
        have hin := (incidence_count_mean hR hw hr v).trans
          (mul_le_mul_of_nonneg_left (fibre_mean_le hF _ _ (fun σ _ => entered_count_le (σ := σ) ha hw hr))
            (div_nonneg (by norm_num) hw.le))
        calc
          _ ≤ fibreMean W (fun σ => 2 +
            (countEntered W σ (fun G q => IsIncidence G v q (answer σ q)) : ℝ)) := by
            apply fibre_mean_mono
            intro σ hf
            exact_mod_cast successes_le_charged_incidences ha hR hr hf hv
          _ ≤ _ := by
            rw [fibre_mean_add]
            exact add_le_add (fibre_mean_le hF _ 2 fun _ _ => le_rfl) hin
    calc
      _ ≤ B / (W.p₀ / 2) := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      _ = _ := by field_simp
  have h₁ := hD W.mark₁ (by simp)
  have h₂ := hD W.mark₂ (by simp)
  calc
    _ ≤ (2 / W.w) * (fibreMean W (fun σ => (D W σ W.mark₁ : ℝ)) +
      fibreMean W (fun σ => (D W σ W.mark₂ : ℝ))) := merger_mass_le_opportunities hR hw hr
    _ ≤ (2 / W.w) * (2 / W.p₀ * B + 2 / W.p₀ * B) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (div_nonneg (by norm_num) hw.le)
    _ = _ := by
      have amplitude : (2 / W.w) * (2 / W.p₀ * B + 2 / W.p₀ * B) =
          8 / (W.p₀ * W.w) * B := by field_simp; ring
      rw [amplitude]
      by_cases ha : W.arr = .fastFirst <;> simp [B, H, mergerBound, ha]

end LuceCycles.TwoPaths.FiniteCoreProof
