-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Diagonal

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.Statements

/-- Lemma 6.1 (Conditional hole assignments), lem:holes. -/
def lem_holes : Prop :=
  (∀ (θ τ t : ℝ), 0 < θ → 0 < τ →
    holeEdgeWeight .late θ τ t =
      holeG (θ * τ) / τ * Real.exp (-θ * (t - τ))) ∧
  (∀ (θ τ : ℝ), 0 < θ → 0 < τ → ∀ x ∈ Set.Icc (0 : ℝ) τ,
    chance (cond (expMeasure θ) (Set.Iio τ)) (Set.Iic x) = clockCDF θ x / clockCDF θ τ) ∧
  ∀ (m k : ℕ) (d : ℝ) (side : Square), slopeRange d → 1 ≤ k → k < m →
    let θ := rate (n := m) .fastFirst d
    let μ := clocksLaw m .fastFirst d
    let observe := squareObservation (m := m) side k
    let holes := fun t => holeMatching (m := m) side k (rankMap t)
    let more := fun t => (observe t, holes t)
    ∀ᵐ t ∂μ,
      let τ := squareThreshold side k t
      let (times, G) := observe t
      conditionalLaw μ holes observe t = weightedFinite (possibleHoleMatchings side k G)
        (holeWeight side θ times τ) ∧
      conditionalLaw μ (unknownClocks side k) more t =
        unknownClocksLaw side θ τ G (holes t)

/-- Lemma 6.2 (Encounters with a new vertex), lem:encounters. -/
def lem_encounters : Prop :=
  ∀ (a A C ε ρ cZ : ℝ), 0 < a → a < A → 0 < C → 0 < ε → 0 < ρ →
    Real.exp ρ - 1 < ε → 0 < cZ →
    ∃ B₀ W₀ : ℝ, 0 < B₀ ∧ 1 ≤ W₀ ∧
      ∀ B ≥ B₀, ∀ W ≥ W₀, EncounterBounds ⟨a, A, C, ε, ρ, cZ, B, W⟩

/-- Lemma 6.3 (Frequency of irregular steps), lem:irregular. -/
def lem_irregular : Prop :=
  ∃ p : RegularParameters, p.Valid ∧ EncounterBounds p ∧ IrregularEnvelope p

/-- Lemma 6.4 (Forward survival, fast first), lem:forward. -/
def lem_forward : Prop :=
  ∃ W C : ℝ, 0 < W ∧ 0 < C ∧
    ∀ w : ℝ, 1 ≤ w → W ≤ w →
      let d := w⁻¹
      ∃ φ : ℕ → ℝ, (∀ L, 0 ≤ φ L) ∧ (Summable fun L => φ (L + 1)) ∧
        (∑' L, φ (L + 1)) ≤ C * w ^ 2 ∧
        ∀ (n : ℕ) (s : Fin n), 2 ≤ n →
          (∀ L : ℕ, 1 ≤ L →
            chance (permLaw n .fastFirst d) {σ | index s + L ≤ maxLayer index σ s} ≤ φ L) ∧
          expectedCycle .fastFirst d s ≤ C * w ^ 2

end LuceCycles.Statements
