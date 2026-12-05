-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.FiniteCore.Partition

open Equiv MeasureTheory ProbabilityTheory Set
open scoped BigOperators
open LuceCycles.Tier2

namespace LuceCycles.TwoPaths.FiniteCoreProof

open MarkedPaths

variable {n : ℕ} {W : WindowData n} {s₁ : ℕ}

private noncomputable def queryEventAt {m : ℕ} (E : Fin m → Set (Perm (Fin n))) :
    ℕ → Set (Perm (Fin n))
  | 0 => ∅
  | t + 1 => if h : t < m then E ⟨t, h⟩ else ∅

private theorem sum_query_events (μ : Measure (Perm (Fin n))) {m : ℕ}
    (E : Fin m → Set (Perm (Fin n))) :
    (∑ t ∈ Finset.range (m + 1), chance μ (queryEventAt E t)) = ∑ t, chance μ (E t) := by
  rw [Finset.sum_range_succ', show chance μ (queryEventAt E 0) = 0 by simp [queryEventAt, chance],
    add_zero, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t _
  simp [queryEventAt, t.isLt]

def enteredOpportunity (W : WindowData n) (P : PartialGraph n → WindowQuery n → Prop)
    (t : Fin (windowQueries W).length) : Set (Perm (Fin n)) :=
  {σ | σ ∈ fibre W ∧ EnteredQuery W σ t.val ∧
    P (windowState W σ t.val) ((windowQueries W).get t)}

def opportunityAnswer (W : WindowData n) (A : PartialGraph n → WindowQuery n → Fin n → Prop)
    (t : Fin (windowQueries W).length) : Set (Perm (Fin n)) :=
  {σ | A (windowState W σ t.val) ((windowQueries W).get t) (answer σ ((windowQueries W).get t))}

private theorem opportunity_observable (hR : 0 < W.R) (hr : WindowRange W s₁)
    (P : PartialGraph n → WindowQuery n → Prop) (t : ℕ) :
    PrefixObservable (windowObservation W) t (queryEventAt (enteredOpportunity W P) t) := by
  classical
  cases t with
  | zero => intro _ _ _; simp [queryEventAt]
  | succ t =>
    by_cases ht : t < (windowQueries W).length
    · simp only [queryEventAt, dif_pos ht]
      intro σ π h
      have hf := observation_fibre_iff h
      have hg := observation_graph_eq le_rfl ht.le h
      change (π ∈ fibre W ∧ _ ∧ _) ↔ (σ ∈ fibre W ∧ _ ∧ _)
      rw [hg]
      exact ⟨fun hp => ⟨hf.mp hp.1,
          (window_tests_observable W s₁ t σ π hR hr ht.le (hf.mp hp.1) hp.1 hg.symm).2.1.mpr hp.2.1,
          hp.2.2⟩,
        fun hs => ⟨hf.mpr hs.1,
          (window_tests_observable W s₁ t σ π hR hr ht.le hs.1 (hf.mpr hs.1) hg.symm).2.1.mp hs.2.1,
          hs.2.2⟩⟩
    · intro _ _ _; simp [queryEventAt, ht]

private theorem opportunity_node_mass (hR : 0 < W.R) (hr : WindowRange W s₁)
    {σ : Perm (Fin n)} (hf : σ ∈ fibre W) (t : Fin (windowQueries W).length)
    (A : PartialGraph n → WindowQuery n → Fin n → Prop) :
    let node := prefixNode (windowObservation W) (t.val + 1) σ
    let G := windowState W σ t.val
    let q := (windowQueries W).get t
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows G)
    chance (fibreLaw W) (node ∩ opportunityAnswer W A t) =
      chance (fibreLaw W) node * chance ν {π | A G q (answer π q)} := by
  intro node G q ν
  have eq : node ∩ opportunityAnswer W A t = node ∩ {π | A G q (answer π q)} := by
    ext π
    constructor <;> rintro ⟨hn, ha⟩ <;> refine ⟨hn, ?_⟩
    · change A (windowState W π t.val) q (answer π q) at ha
      rwa [observation_graph_eq le_rfl t.isLt.le hn] at ha
    · change A (windowState W π t.val) q (answer π q)
      rw [observation_graph_eq le_rfl t.isLt.le hn]
      exact ha
  rw [eq]
  exact observed_prefix_mass hR hr hf t.isLt.le _

/-- Sum conditional answer bounds at the entered pre-query nodes
  (9.8c, 3403–3419 and 3430–3454). -/
theorem opportunity_masses (hR : 0 < W.R) (hr : WindowRange W s₁)
    (P : PartialGraph n → WindowQuery n → Prop) (A : PartialGraph n → WindowQuery n → Fin n → Prop)
    (c : ℝ) :
    let μ := fibreLaw W
    let L := enteredOpportunity W P
    let J := opportunityAnswer W A
    let localMass := fun (t : Fin (windowQueries W).length) (σ : Perm (Fin n)) =>
      let G := windowState W σ t.val
      let q := (windowQueries W).get t
      chance (uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows G))
        {π | A G q (answer π q)}
    ((∀ t, ∀ σ ∈ L t, c ≤ localMass t σ) →
      c * (∑ t, chance μ (L t)) ≤ ∑ t, chance μ (L t ∩ J t)) ∧
    ((∀ t, ∀ σ ∈ L t, localMass t σ ≤ c) →
      (∑ t, chance μ (L t ∩ J t)) ≤ c * (∑ t, chance μ (L t))) := by
  classical
  intro μ L J localMass
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (uniformOn (fibre W)))
  let m := (windowQueries W).length
  have hsum := opportunity_sum (Perm (Fin n)) (Prop × PartialGraph n) μ (windowObservation W)
    (queryEventAt L) (queryEventAt J) (m + 1) c (fun t _ => opportunity_observable hR hr P t)
  have hshift :
      (∑ t ∈ Finset.range (m + 1), chance μ (queryEventAt L t ∩ queryEventAt J t)) =
        ∑ t, chance μ (L t ∩ J t) := by
    rw [← sum_query_events μ (fun t => L t ∩ J t)]
    apply Finset.sum_congr rfl
    intro t ht
    cases t with
    | zero => simp [queryEventAt]
    | succ t =>
      have hv : t < (windowQueries W).length := by simpa [m] using ht
      simp [queryEventAt, hv]
  constructor
  · intro h
    rw [← sum_query_events μ L, ← hshift]
    apply hsum.1
    intro u hu σ hσ
    cases u with
    | zero => exact (show σ ∈ (∅ : Set _) from hσ).elim
    | succ t =>
      have ht : t < (windowQueries W).length := Nat.lt_of_succ_lt_succ hu
      have hs : σ ∈ L ⟨t, ht⟩ := by simpa only [queryEventAt, dif_pos ht] using hσ
      simp only [queryEventAt, dif_pos ht]
      have hm : chance μ
          (prefixNode (windowObservation W) (t + 1) σ ∩ J ⟨t, ht⟩) =
          chance μ (prefixNode (windowObservation W) (t + 1) σ) * localMass ⟨t, ht⟩ σ :=
        opportunity_node_mass hR hr hs.1 ⟨t, ht⟩ A
      rw [hm, mul_comm c]
      exact mul_le_mul_of_nonneg_left (h _ σ hs) measureReal_nonneg
  · intro h
    rw [← sum_query_events μ L, ← hshift]
    apply hsum.2
    intro u hu σ hσ
    cases u with
    | zero => exact (show σ ∈ (∅ : Set _) from hσ).elim
    | succ t =>
      have ht : t < (windowQueries W).length := Nat.lt_of_succ_lt_succ hu
      have hs : σ ∈ L ⟨t, ht⟩ := by simpa only [queryEventAt, dif_pos ht] using hσ
      simp only [queryEventAt, dif_pos ht]
      have hm : chance μ
          (prefixNode (windowObservation W) (t + 1) σ ∩ J ⟨t, ht⟩) =
          chance μ (prefixNode (windowObservation W) (t + 1) σ) * localMass ⟨t, ht⟩ σ :=
        opportunity_node_mass hR hr hs.1 ⟨t, ht⟩ A
      rw [hm, mul_comm c]
      exact mul_le_mul_of_nonneg_left (h _ σ hs) measureReal_nonneg

noncomputable def fibreMean (W : WindowData n) (f : Perm (Fin n) → ℝ) : ℝ :=
  ∑ σ ∈ (fibre W).toFinite.toFinset, chance (fibreLaw W) {σ} * f σ

theorem fibre_mean_le (hF : (fibre W).Nonempty) (f : Perm (Fin n) → ℝ) (b : ℝ)
    (h : ∀ σ ∈ fibre W, f σ ≤ b) : fibreMean W f ≤ b := by
  classical
  let μ := fibreLaw W
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn (Set.toFinite _) hF
  have hmass : chance μ (fibre W) = 1 := by
    have hm := chance_inter_support (uniform_supported (fibre W)) univ
    rw [univ_inter] at hm
    change chance μ (fibre W) = chance μ univ at hm
    exact hm.trans (by simp [chance])
  calc
    _ ≤ ∑ σ ∈ (fibre W).toFinite.toFinset, chance μ {σ} * b := by
      apply Finset.sum_le_sum
      intro σ hσ
      exact mul_le_mul_of_nonneg_left (h σ ((Set.Finite.mem_toFinset _).mp hσ)) measureReal_nonneg
    _ = b := by rw [← Finset.sum_mul, ← chance_sum, hmass, one_mul]

theorem fibre_mean_mono {f g : Perm (Fin n) → ℝ} (h : ∀ σ ∈ fibre W, f σ ≤ g σ) :
    fibreMean W f ≤ fibreMean W g := by
  classical
  exact Finset.sum_le_sum fun σ hσ =>
    mul_le_mul_of_nonneg_left (h σ ((Set.Finite.mem_toFinset _).mp hσ)) measureReal_nonneg

theorem fibre_mean_add (W : WindowData n) (f g : Perm (Fin n) → ℝ) :
    fibreMean W (fun σ => f σ + g σ) = fibreMean W f + fibreMean W g := by
  simp only [fibreMean, mul_add, Finset.sum_add_distrib]

private noncomputable def eventCount {ι : Type*} [Fintype ι] (P : ι → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem count_entered_as_events (W : WindowData n) (σ : Perm (Fin n))
    (P : PartialGraph n → WindowQuery n → Prop) :
    countEntered W σ P =
      eventCount (fun t : Fin (windowQueries W).length => EnteredQuery W σ t.val ∧
        P (windowState W σ t.val) ((windowQueries W).get t)) := by
  classical
  unfold countEntered eventCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem sum_event_chances {ι : Type*} [Fintype ι] (W : WindowData n)
    (P : ι → Perm (Fin n) → Prop) :
    (∑ t, chance (fibreLaw W) {σ | σ ∈ fibre W ∧ P t σ}) =
      fibreMean W (fun σ => (eventCount (fun t => P t σ) : ℝ)) := by
  classical
  let μ := fibreLaw W
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (uniformOn (fibre W)))
  let S := (fibre W).toFinite.toFinset
  change (∑ t, chance μ {σ | σ ∈ fibre W ∧ P t σ}) = _
  calc
    _ = ∑ t, ∑ σ ∈ S, if P t σ then chance μ {σ} else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [chance_sum μ, ← Finset.sum_filter]
      congr 1
      ext σ
      simp [S]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem sum_opportunity_chances (W : WindowData n) (P : PartialGraph n → WindowQuery n → Prop) :
    (∑ t, chance (fibreLaw W) (enteredOpportunity W P t)) =
      fibreMean W (fun σ => (countEntered W σ P : ℝ)) := by
  simp_rw [count_entered_as_events W _ P]
  exact sum_event_chances W _

theorem sum_opportunity_answers (W : WindowData n) (P : PartialGraph n → WindowQuery n → Prop)
    (A : PartialGraph n → WindowQuery n → Fin n → Prop) :
    (∑ t, chance (fibreLaw W) (enteredOpportunity W P t ∩ opportunityAnswer W A t)) =
      fibreMean W (fun σ => (countEntered W σ (fun G q => P G q ∧ A G q (answer σ q)) : ℝ)) := by
  classical
  simp_rw [count_entered_as_events]
  rw [← sum_event_chances W (fun t σ => EnteredQuery W σ t.val ∧
    (P (windowState W σ t.val) ((windowQueries W).get t) ∧
    A (windowState W σ t.val) ((windowQueries W).get t) (answer σ ((windowQueries W).get t))))]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  ext σ
  simp only [enteredOpportunity, opportunityAnswer, mem_inter_iff, mem_setOf_eq]
  tauto

end LuceCycles.TwoPaths.FiniteCoreProof
