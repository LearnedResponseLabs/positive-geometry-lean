-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.InitialLaw.Observations
import LuceCycles.Tier1.CycleFacts

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.TwoPaths.Assembly

theorem chance_complement {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {E : Set α} (hE : MeasurableSet E) :
    chance μ Eᶜ = 1 - chance μ E := by
  simp [chance, measureReal_compl hE]

private theorem measurable_rank_deadline_predicate {n : ℕ} {E : Set (DeadlineSample n)}
    (hE : ∀ x y : DeadlineSample n, rankMap x.1 = rankMap y.1 →
      deadlinesFrom (deadlineObservation x) = deadlinesFrom (deadlineObservation y) →
      (x ∈ E ↔ y ∈ E)) : MeasurableSet E := by
  let data := fun tx : DeadlineSample n => (rankMap tx.1, finiteDeadlines tx)
  have hd : Measurable data :=
    InitialLaw.measurable_rank.prodMk InitialLaw.measurable_deadline_counts
  have heq : E = data ⁻¹' (data '' E) := by
    ext tx
    constructor
    · exact fun hx => ⟨tx, hx, rfl⟩
    · rintro ⟨y, hy, hdata⟩
      apply (hE y tx (congrArg Prod.fst hdata) _).mp hy
      rw [← InitialLaw.deadline_counts_val y, ← InitialLaw.deadline_counts_val tx]
      exact congrArg (fun p i => (p.2 i).val) (show
        (rankMap y.1, finiteDeadlines y) = (rankMap tx.1, finiteDeadlines tx) from hdata)
  rw [heq]
  exact hd (Set.toFinite _).measurableSet

theorem measurable_clock_event {n : ℕ} (E : Equiv.Perm (Fin n) → (Fin n → ℕ) → Prop) :
    MeasurableSet {tx : DeadlineSample n | E (rankMap tx.1)
      (deadlinesFrom (deadlineObservation tx))} := by
  apply measurable_rank_deadline_predicate
  intro x y hσ hb
  change E (rankMap x.1) (deadlinesFrom (deadlineObservation x)) ↔
    E (rankMap y.1) (deadlinesFrom (deadlineObservation y))
  rw [hσ, hb]

private theorem measurable_singleton_supply {n : ℕ} (arr : Arrangement) (K d p₀ : ℝ) :
    MeasurableSet {tx : DeadlineSample n | SingletonSupply arr K d p₀ tx} := by
  apply measurable_rank_deadline_predicate
  intro x y hσ hb
  change SingletonSupply arr K d p₀ x ↔ SingletonSupply arr K d p₀ y
  simp only [SingletonSupply, graphAtCut_eq_cutGraph, graphAtSecondary_eq_secondaryGraph, hσ, hb]

private def clockEvent {n : ℕ} (arr : Arrangement) (A₂ B₁ K d : ℝ) :
    Set (DeadlineSample n) :=
  let R : ℝ := windowR K d
  {tx |
    (∀ j : Fin n, CentringRange B₁ d j → CentredAt A₂ d tx.1 j) ∧
    (arr = .fastLast → ∀ j : Fin (n / 2), CentringRange B₁ d j →
      CentredAt A₂ d (tx.1 ∘ highLabel) j) ∧
    (∀ j : Fin n, R / 4 ≤ (index j : ℝ) → (index j : ℝ) ≤ n - R / 4 →
      CandidateCount (width d) (activeCount tx (orderedTime tx.1 j))) ∧
    (∀ i : Fin n,
      |(index (rankMap tx.1 i) : ℝ) - nominalRank arr i| ≤ R / 20 ∧
      |(deadlinesFrom (deadlineObservation tx) i : ℝ) - nominalRank arr i| ≤ R / 20) ∧
    (arr = .fastLast → HighDeadlinesBounded K d tx)}

/-- The simultaneous clock and supply event at lines 3316–3322 has probability tending to one. -/
theorem good_event_high_probability {A₂ B₁ K C c' p₀ : ℝ}
    (clocks : WindowClockEstimates A₂ B₁ K C c') (supply : SupplyEstimate K p₀)
    {d : ℕ → ℝ} {c : ℝ} {arr : Arrangement} (hc : InCriticalWindow d c) :
    WithHighProbability (fun k => deadlineLaw (k + 1) arr (d (k + 1)))
      (fun k => GoodEvent arr A₂ B₁ K (d (k + 1)) p₀) := by
  let μ := fun k => deadlineLaw (k + 1) arr (d (k + 1))
  let T := fun k => clockEvent (n := k + 1) arr A₂ B₁ K (d (k + 1))
  let S := fun k => {tx : DeadlineSample (k + 1) | SingletonSupply arr K (d (k + 1)) p₀ tx}
  have hs : Tendsto (fun k => chance (μ k) (S k)) atTop (𝓝 1) := supply d c arr hc
  have ht : Tendsto (fun k => chance (μ k) (T k)) atTop (𝓝 1) := by
    simpa only [WithHighProbability, μ, T, clockEvent, CandidateCount, Nat.cast_add,
      Nat.cast_one] using (clocks.2 d c arr hc)
  have hl : Tendsto (fun k => chance (μ k) (T k) + chance (μ k) (S k) - 1) atTop (𝓝 1) := by
    simpa using (ht.add hs).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
    (fun _ => Tier1.chance_le_one _ _)
  intro k
  have hS : MeasurableSet (S k) := measurable_singleton_supply _ _ _ _
  have hsum := measureReal_union_add_inter (μ := μ k) (s := T k) hS
  have hle : (μ k).real (T k ∪ S k) ≤ 1 := measureReal_le_one
  have hgood : T k ∩ S k = GoodEvent arr A₂ B₁ K (d (k + 1)) p₀ := by
    ext tx
    cases arr <;> simp [T, S, clockEvent, GoodEvent, UpperDeadlines,
      HighDeadlinesBounded, secondaryLength, and_assoc]
  rw [hgood] at hsum
  change (μ k).real (T k) + (μ k).real (S k) - 1 ≤ (μ k).real _
  linarith

end LuceCycles.TwoPaths.Assembly
