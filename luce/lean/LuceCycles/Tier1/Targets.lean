-- SPDX-License-Identifier: Apache-2.0
import LuceCycles

/-!
# Comparison targets of the group-1 proof collection

Comparison declarations; do not edit. The accepted statements are
in `LuceCycles.Statements`. Theorem 2.12 is accepted as one conjunction of its three parts. Only
part (a) is a group-1 target, so it is named here. The theorem below checks, by definitional
unfolding, that it is exactly the first conjunct of the accepted statement.
-/

open Filter MeasureTheory

namespace LuceCycles.Tier1

/-- Theorem 2.12(a): the first conjunct of `LuceCycles.Statements.thm_largest`. -/
def thm_largest_a : Prop :=
  ∃ C : ℝ, ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
    WithHighProbability (pathLaws arr d)
      (fun k => {σ | (largestCycle σ : ℝ) ≤ C * largestScale (k + 1) (d (k + 1))})

/-- `thm_largest_a` is the first conjunct of the accepted Theorem 2.12. -/
theorem thm_largest_a_of_thm_largest : Statements.thm_largest → thm_largest_a :=
  fun h => h.1

end LuceCycles.Tier1
