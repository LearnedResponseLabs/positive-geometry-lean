-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Assignments

open MeasureTheory ProbabilityTheory

namespace LuceCycles.Statements

universe u

/-- Lemma 4.1 (Conditional assignments), lem:cond-assign. -/
def lem_cond_assign : Prop :=
  ∀ (n : ℕ) (θ : Fin n → ℝ) (hθ : ∀ i, 0 < θ i) (B : Type u) [MeasurableSpace B]
    [MeasurableSingletonClass B] (bin : ℝ → B),
    Measurable bin → (∀ x, Set.OrdConnected {t : ℝ | 0 < t ∧ bin t = x}) →
    ∀ choose : (Fin n → B) → (Fin n → ℝ) → Finset (Fin n),
      letI := raceLaw_probability hθ
      let observe := assignmentObservation θ bin choose
      Measurable observe →
      ∀ᵐ clocks ∂raceLaw θ,
        let (t, b, G) := observe clocks
        let μ := conditionalLaw (raceLaw θ) rankMap observe clocks
        ∀ H : PartialGraph n, 0 < chance μ (completions H) →
          let G' := combineGraphs G H
          let S := binCompletions bin t b G'
          let ν := cond μ (completions H)
          ν = weightedFinite S (assignmentWeight θ t G') ∧
          iIndepFun (fun x π => binMatching b x G' π) ν ∧
          (∀ x : B, ν.map (binMatching b x G') =
            weightedFinite (binMatching b x G' '' S) (partialWeight θ t)) ∧
          ∀ (x : B) (lo hi bound : ℝ),
            (∀ j ∈ binSlots bin t x G', t j ∈ Set.Icc lo hi) →
            (∀ i ∈ binRows b x G', θ i * (hi - lo) ≤ bound) →
            (∀ π ∈ S, ∀ i ∈ binRows b x G', ∀ i' ∈ binRows b x G',
              assignmentWeight θ t G' ((Equiv.swap i i').trans π) /
                assignmentWeight θ t G' π ∈ Set.Icc (Real.exp (-bound)) (Real.exp bound)) ∧
            SwitchBound ν G' (binRows b x G') (binSlots bin t x G') (Real.exp bound)

/-- Lemma 4.2 (Completing a block with external paths), lem:block. -/
def lem_block : Prop :=
  ∀ (n b : ℕ) (G : PartialGraph n) (rows slots : Finset (Fin n))
    (μ : Measure (Equiv.Perm (Fin n))) (K : ℝ), IsProbabilityMeasure μ →
    1 ≤ b → b ≤ (externalSlots G rows slots).card →
    (∀ i ∈ rows, FreeLabel G i) → (∀ j ∈ slots, FreeSlot G j) →
    SupportedBy μ {σ ∈ completions G | σ '' (rows : Set (Fin n)) = slots} →
    SwitchBound μ G rows slots K →
    let finish := fun σ => extendGraph G σ (fun i j => i ∈ rows ∧ j ∈ slots)
    (∀ s, ¬ ClosedComponent G s →
      chance μ {σ | ClosedComponent (finish σ) s} ≤ K / b) ∧
    (∀ s t, ¬ ClosedComponent G s → ¬ ClosedComponent G t → ¬ SameComponent G s t →
      chance μ {σ | SameComponent (finish σ) s t} ≤ 2 * K / b)

/-- Lemma 4.3 (Holding back slots), lem:holdback. -/
def lem_holdback : Prop :=
  ∀ (n m k : ℕ) (G : PartialGraph n) (held : Finset (Fin n))
      (μ : Measure (Equiv.Perm (Fin n))) (K : ℝ), IsProbabilityMeasure μ →
    1 ≤ k → k ≤ m → held.card = k →
    Set.ncard {j | FreeSlot G j} = m → (∀ j ∈ held, FreeSlot G j) →
    SupportedBy μ (completions G) →
    SwitchBound μ G {i | FreeLabel G i} {j | FreeSlot G j} K →
    ∀ ν, HoldbackOrderLaw μ ν →
      let atStep := holdbackHistory G held
      (∀ s, ¬ ClosedComponent G s →
        chance ν {sample | ∃ r ≤ m - k, ClosedComponent (atStep r sample) s} ≤ K / k) ∧
      (∀ s t, ¬ ClosedComponent G s → ¬ ClosedComponent G t → ¬ SameComponent G s t →
        chance ν {sample | ∃ r ≤ m - k, SameComponent (atStep r sample) s t} ≤ 2 * K / k)

/-- Lemma 4.4 (The final matching), lem:final. -/
def lem_final : Prop :=
  ∀ (n k : ℕ) (G : PartialGraph n) (μ : Measure (Equiv.Perm (Fin n))),
    IsProbabilityMeasure μ → SupportedBy μ (completions G) →
    Set.ncard {i | FreeLabel G i} = k → Set.ncard {j | FreeSlot G j} = k →
    (∀ ε : ℝ, (∀ π ∈ completions G, ∀ σ ∈ completions G,
      RatioBound (Real.exp ε) (chance μ {π}) (chance μ {σ})) →
        finiteTV μ (uniformCompletion G) ≤ 1 - Real.exp (-ε)) ∧
    (∀ K : ℝ, 1 ≤ K → SwitchBound μ G {i | FreeLabel G i} {j | FreeSlot G j} K →
      ∀ s t, ¬ ClosedComponent G s → ¬ ClosedComponent G t → ¬ SameComponent G s t →
        1 / (1 + K) ≤ chance μ {σ | σ.SameCycle s t})

/-- Lemma 4.5 (Weighted uniform completion), lem:weighted. -/
def lem_weighted : Prop :=
  ∀ (μ : (k : ℕ) → Measure (PartialGraph (k + 1) × Equiv.Perm (Fin (k + 1))))
    (prob : ∀ k, IsProbabilityMeasure (μ k)),
    (∀ k, SupportedBy (μ k) {gσ | gσ.2 ∈ completions gσ.1}) →
    WeightedHypotheses μ (fun _ => Prod.fst) →
    (letI : ∀ k, IsProbabilityMeasure (μ k) := prob
     (∀ k, ∀ᵐ gσ ∂μ k, conditionalLaw (μ k) Prod.snd Prod.fst gσ =
        uniformCompletion gσ.1) ∨
     InProbability μ (fun k => completionDistance (μ k) Prod.snd Prod.fst Prod.fst) 0) →
    WeakLimit (fun k => (μ k).map (normalizedCycles ∘ Prod.snd)) poissonDirichlet ∧
    ∀ s : (k : ℕ) → Fin (k + 1),
      WithHighProbability μ (fun k => {gσ | ¬ ClosedComponent gσ.1 (s k)}) →
      WeakLimit (fun k => (μ k).map (fun gσ => (cycleLength gσ.2 (s k) : ℝ) / (k + 1)))
        uniform01

end LuceCycles.Statements
