-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Comparison

open MeasureTheory
open scoped BigOperators

namespace LuceCycles.Statements

/-- Lemma 8.1 (The two-colour law), lem:twocolour. -/
def lem_twocolour : Prop :=
  ∃ W C : ℝ, 0 < W ∧ 0 < C ∧
    ∀ d : ℝ, slopeRange d → W ≤ width d →
      ∃ ψ : ℕ → ℝ, (∀ L, 0 ≤ ψ L) ∧ (Summable fun L => ψ (L + 1)) ∧
        (∑' L, ψ (L + 1)) ≤ C * width d ^ 2 ∧
        ∀ (m : ℕ) (s : Coloured m), 2 ≤ m →
          (∀ L : ℕ, 1 ≤ L →
            chance (twoCopies m d)
              {uv | index (layer s) + L ≤ maxLayer (index ∘ layer) (twoColour uv.1 uv.2) s}
              ≤ ψ L) ∧
          (∫ uv, (cycleLength (twoColour uv.1 uv.2) s : ℝ) ∂twoCopies m d) ≤ C * width d ^ 2

/-- Lemma 8.2 (Comparison with the two-colour law), lem:comparison. -/
def lem_comparison : Prop :=
  ∃ C₀ c C W : ℝ, 0 < C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < W ∧
    ∀ (n : ℕ) (d : ℝ), 2 ≤ n → slopeRange d →
      let m := n / 2
      ∃ μ : Measure (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Fin (m + 1)),
        IsProbabilityMeasure μ ∧
        μ.map Prod.fst = permLaw n .fastLast d ∧
        μ.map (fun ω => ω.2.1) = auxiliaryLaw n d ∧
        (∀ᵐ ω ∂μ, ∀ j : Fin n, j ∉ comparisonBand n ω.2.2.val →
          ω.1.symm j = ω.2.1.symm j) ∧
        (∀ L : ℝ, C₀ * width d ≤ L → L < m →
          chance μ {ω | L < (ω.2.2.val : ℝ)} ≤
            min 1 (C * width d * Real.exp (-c * L / width d) + C * Real.exp (-c * L))) ∧
        (∀ᵐ ω ∂μ,
          let Q := comparisonRegion ω.2.1 ω.2.2.val
          (∀ s : Fin n, (↑(markedCycle ω.1 s) : Set (Fin n)) ⊆ Q ∨
            (markedCycle ω.1 s = markedCycle ω.2.1 s ∧
              Disjoint (↑(markedCycle ω.1 s) : Set (Fin n)) Q ∧
              ∀ i ∈ markedCycle ω.1 s, ω.1 i = ω.2.1 i)) ∧
          ∀ s : Fin n, Odd (cycleLength ω.1 s) → s ∈ Q) ∧
        (W ≤ width d →
          (∫ ω, ((comparisonRegion ω.2.1 ω.2.2.val).ncard : ℝ) ∂μ) ≤ C * width d ^ 2 ∧
          ∀ s : Fin n, expectedCycle .fastLast d s ≤ C * width d ^ 2)

end LuceCycles.Statements
