-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Parity
import LuceCycles.Defs.Dust

open Filter MeasureTheory
open scoped ENNReal Topology

namespace LuceCycles.Statements

/-- Theorem 2.1 (Cycle scale), thm:scale. -/
def thm_scale : Prop :=
  ∃ a A : ℝ, scaleBounds a A

/-- Theorem 2.2 (Poisson–Dirichlet side), thm:pd. -/
def thm_pd : Prop :=
  ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d →
    Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0) →
    WeakLimit (rankedCycleLaws arr d) poissonDirichlet ∧
    ∀ s : (k : ℕ) → Fin (k + 1),
      WeakLimit (fun k => (pathLaws arr d k).map
        (fun σ => (cycleLength σ (s k) : ℝ) / (k + 1))) uniform01

/-- Theorem 2.3 (Microscopic side), thm:micro. The constant is shared with Theorem 2.1. -/
def thm_micro : Prop :=
  (∀ A : ℝ, (∃ a : ℝ, scaleBounds a A) →
    ∀ (arr : Arrangement) (n : ℕ) (d ε : ℝ), 0 < n → slopeRange d → 0 < ε →
      chance (permLaw n arr d) {σ | ε * n < (largestCycle σ : ℝ)} ≤
        A / (ε ^ 2 * n * d ^ 2)) ∧
  (∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
    InProbability (pathLaws arr d) (fun k σ => (largestCycle σ : ℝ) / (k + 1)) 0)

/-- Theorem 2.4 (Odd cycles with the fast labels last), thm:odd. -/
def thm_odd : Prop :=
  (∀ d : ℝ, slopeRange d → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ C) ∧
  (∀ d : ℝ, slopeRange d → ∀ ε > (0 : ℝ), ∃ M : ℕ,
    ∀ᶠ k : ℕ in atTop, chance (permLaw (k + 1) .fastLast d) {σ | M < oddCycles σ} < ε) ∧
  (∃ C dStar : ℝ, 0 < C ∧ 0 < dStar ∧
    ∀ (n : ℕ) (d : ℝ), 0 < n → slopeRange d → d ≤ dStar →
      (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ C * (d ^ 2)⁻¹) ∧
  (∀ d : ℕ → ℝ, slopeSequence d → AboveThreshold d →
    InProbability (pathLaws .fastLast d) (fun k σ => (oddPoints σ : ℝ) / (k + 1)) 0)

/-- Theorem 2.5 (Parity limits with the fast labels last), thm:parity. -/
def thm_parity : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ d : ℝ, slopeRange d →
    ∃ μOdd μEven : Measure (ℕ × ℕ), IsProbabilityMeasure μOdd ∧ IsProbabilityMeasure μEven ∧
      let μ := fun odd : Bool => if odd then μOdd else μEven
      let ν := fun n : ℕ => (permLaw n .fastLast d).map oddStatistics
      (∀ odd : Bool, Tendsto
        (fun k : ℕ => oddStatisticsTV (ν (paritySize odd k)) (μ odd)) atTop (𝓝 0)) ∧
      ((∀ n : ℕ, 0 < n → parityNoise.map (centeredRace n d) = permLaw n .fastLast d) ∧
        ∀ᵐ E ∂parityNoise, ∀ odd : Bool, ∃ cycles : Set (Set (ℤ × ℤ)),
          ∀ᶠ k : ℕ in atTop, centeredOddCycles (paritySize odd k) d E = cycles) ∧
      ((∀ᵐ p ∂μOdd, Odd p.1 ∧ Odd p.2) ∧
        (∀ᵐ p ∂μEven, Even p.1 ∧ Even p.2) ∧
        Disjoint {p | 0 < μOdd {p}} {p | 0 < μEven {p}}) ∧
      ((∀ᵐ E ∂parityNoise,
          (∀ i, (rightOvertakes d E i).Finite ∧ (leftOvertaken d E i).Finite) ∧
          Function.Bijective (balancedRank d E) ∧
          ∀ odd : Bool, Function.Bijective (reflectedRank odd d E) ∧
            (∀ i, (forwardOrbit (reflectedRank odd d E) i).Finite) ∧
            (oddOrbits (reflectedRank odd d E)).Finite) ∧
        ∀ odd : Bool, μ odd = parityLimitLaw odd d) ∧
      (∀ n : ℕ, 0 < n →
        let odd := decide (Odd n)
        let bound := 5 * Real.exp (-parityRate d * n)
        chance parityNoise {E | ∃ m : ℕ, n ≤ m ∧ m % 2 = n % 2 ∧
          centeredOddCycles m d E ≠ oddCycleEdges (reflectedRank odd d E)} ≤ bound ∧
        oddStatisticsTV (ν n) (μ odd) ≤ bound) ∧
      (∀ n : ℕ, 0 < n →
        let odd := decide (Odd n)
        let bound := C * Real.exp (-c * n * d ^ 2 / Real.log (Real.exp 1 / d))
        chance parityNoise {E | ∃ m : ℕ, n ≤ m ∧ m % 2 = n % 2 ∧
          centeredOddCycles m d E ≠ oddCycleEdges (reflectedRank odd d E)} ≤ bound ∧
        oddStatisticsTV (ν n) (μ odd) ≤ bound ∧
        bound ≤ C * Real.exp (-c * n * d ^ 3))

/-- Corollary 2.6 (The odd mass), cor:odd-tail. -/
def cor_odd_tail : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    (∀ (n : ℕ) (d x : ℝ), 0 < n → slopeRange d → 1 ≤ x →
      chance (permLaw n .fastLast d) {σ | x * (d ^ 2)⁻¹ < (oddPoints σ : ℝ)} ≤
        C * Real.exp (-a * x)) ∧
    (∀ (d : ℝ) (odd : Bool), slopeRange d →
      let μ := parityLimitLaw odd d
      (∀ x ≥ (1 : ℝ), chance μ {p | x * (d ^ 2)⁻¹ < (p.2 : ℝ)} ≤ C * Real.exp (-a * x)) ∧
      ∀ k l : ℕ, Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ l) μ)

/-- Corollary 2.7 (The critical window), cor:window. -/
def cor_window : Prop :=
  (∀ κ : ℝ, 0 < κ → ∃ ε > (0 : ℝ),
    ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d →
      Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (κ ^ 2)) →
        ∀ᶠ k : ℕ in atTop,
          ε ≤ chance (pathLaws arr d k) {σ | ε * (k + 1) ≤ (largestCycle σ : ℝ)}) ∧
  (∃ κ₀ : ℝ, ∀ (κ : ℝ) (d : ℕ → ℝ) (arr : Arrangement), 0 < κ → κ₀ < κ →
    slopeSequence d → Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (κ ^ 2)) →
      NoWeakSubsequence (rankedCycleLaws arr d) poissonDirichlet)

/-- Theorem 2.8 (No Poisson–Dirichlet limit in the window), thm:window. -/
def thm_window : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ Δ > (0 : ℝ),
    ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d →
      Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (κ ^ 2)) →
      limsup (fun k => ∫ σ, cycleSquareSum σ ∂pathLaws arr d k) atTop ≤ 1 / 2 - Δ ∧
        NoWeakSubsequence (rankedCycleLaws arr d) poissonDirichlet

/-- Corollary 2.9 (The Poisson–Dirichlet regime), cor:pd-regime. -/
def cor_pd_regime : Prop :=
  ∀ (β : ℕ → ℝ) (arr : Arrangement), (∀ n : ℕ, 0 < n → 0 < β n) →
    let d := fun n : ℕ => β n / n
    (WeakLimit (rankedCycleLaws arr d) poissonDirichlet ↔
      Tendsto (positiveSizes (fun n : ℕ => β n / Real.sqrt n)) atTop (𝓝 0)) ∧
    (WeakLimit (rankedCycleLaws arr d) poissonDirichlet ↔
      Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0))

/-- Theorem 2.10 (No dust in the critical window), thm:nodust. -/
def thm_nodust : Prop :=
  ∀ (d : ℕ → ℝ) (κ : ℝ), InCriticalWindow d κ → ∀ arr : Arrangement,
    let a := 1 / (64 * (Real.exp 8 - 1))
    let μ := pathLaws arr d
    let mean := fun ε k => ∫ σ, shortCycleMass ε σ ∂μ k
    Tendsto (fun ε : ℝ => limsup (mean ε) atTop) (𝓝[>] 0) (𝓝 0) ∧
    (∃ (C : ℝ) (n₀ : ℕ), ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      mean ε k ≤ C * Real.rpow ε a ∧
      chance (μ k) {σ | (largestCycle σ : ℝ) ≤ ε * (k + 1)} ≤ C * Real.rpow ε a) ∧
    (∀ (φ : ℕ → ℕ) (Λ : Measure (ℕ → ℝ)), StrictMono φ →
      IsProbabilityMeasure Λ → (∀ᵐ x ∂Λ, x ∈ rankedSubprobabilitySimplex) →
      WeakLimit (rankedCycleLaws arr d ∘ φ) Λ → ∀ᵐ x ∂Λ, ∑' j, x j = 1) ∧
    TightNormalizedCycles μ

/-- Theorem 2.11 (Exponential tail), thm:tail. -/
def thm_tail : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (arr : Arrangement) (n : ℕ) (d : ℝ) (s : Fin n) (x : ℝ),
      0 < n → slopeRange d → 1 ≤ x →
      chance (permLaw n arr d) {σ | x * (d ^ 2)⁻¹ < (cycleLength σ s : ℝ)} ≤
        C * Real.exp (-a * x)

/-- Theorem 2.12 (The largest cycle above the threshold), thm:largest. -/
def thm_largest : Prop :=
  (∃ C : ℝ, ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
    WithHighProbability (pathLaws arr d)
      (fun k => {σ | (largestCycle σ : ℝ) ≤ C * largestScale (k + 1) (d (k + 1))})) ∧
  (∀ d₀ : ℝ, slopeRange d₀ → ∃ a > (0 : ℝ),
    ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
      (∀ n : ℕ, 0 < n → d₀ ≤ d n) →
      WithHighProbability (pathLaws arr d)
        (fun k => {σ | a * largestScale (k + 1) (d (k + 1)) ≤ (largestCycle σ : ℝ)})) ∧
  (∃ a₀ > (0 : ℝ), ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
    WithHighProbability (pathLaws arr d)
      (fun k => {σ | a₀ * ((d (k + 1)) ^ 2)⁻¹ ≤ (largestCycle σ : ℝ)}))

end LuceCycles.Statements
