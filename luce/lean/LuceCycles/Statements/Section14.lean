-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Displacement

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LuceCycles.Statements

/-- Conjecture 11.10 (Largest-cycle lower bound), conj:largest. -/
def conj_largest : Prop :=
  ∃ a > (0 : ℝ),
    (∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
      WithHighProbability (pathLaws arr d)
        (fun k => {σ | a * largestScale (k + 1) (d (k + 1)) ≤ (largestCycle σ : ℝ)})) ∧
    ∃ C : ℝ, a ≤ C ∧
      ∀ ε > (0 : ℝ), ∃ M > (1 : ℝ),
        ∀ (n : ℕ) (d : ℝ) (arr : Arrangement),
          0 < n → slopeRange d → M ≤ (n : ℝ) * d ^ 2 →
          1 - ε ≤ chance (permLaw n arr d)
            {σ | a * largestScale n d ≤ (largestCycle σ : ℝ) ∧
              (largestCycle σ : ℝ) ≤ C * largestScale n d}

end LuceCycles.Statements
