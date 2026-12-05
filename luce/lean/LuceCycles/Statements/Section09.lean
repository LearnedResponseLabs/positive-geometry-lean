-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Matching

open MeasureTheory

namespace LuceCycles.Statements

/-- Lemma 9.1 (Fixed-width upper bounds), lem:fixed-width. -/
def lem_fixed_width : Prop :=
  ∀ wStar : ℝ, ∃ C : ℝ,
    ∀ (n : ℕ) (s : Fin n) (a : Arrangement) (d : ℝ),
      2 ≤ n → slopeRange d → 1 ≤ width d → width d ≤ wStar →
        expectedCycle a d s ≤ C

/-- Proposition 9.2, prop:odd. -/
def prop_odd : Prop :=
  (∀ dStar : ℝ, slopeRange dStar → ∃ C : ℝ, ∀ (n : ℕ) (d : ℝ),
    0 < n → dStar ≤ d → d ≤ 1 →
      (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ C) ∧
  (∃ W C : ℝ, 0 < W ∧ 0 < C ∧ ∀ (n : ℕ) (d : ℝ),
    0 < n → slopeRange d → W ≤ width d →
      (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ C * width d ^ 2)

/-- Proposition 9.3, prop:corner. In both arrangements the hidden ranks are at most n − m. -/
def prop_corner : Prop :=
  ∀ (n m : ℕ) (d : ℝ) (a : Arrangement), 1 ≤ m → m ≤ n → slopeRange d →
    let μ := permLaw n a d
    let slow := match a with
      | .fastFirst => finalLabels n m
      | .fastLast => initialLabels n m
    let observe := fun σ : Equiv.Perm (Fin n) =>
      revealEdges σ (fun i j => ¬ (i ∈ slow ∧ j ∈ initialLabels n (n - m)))
    ∀ σ : Equiv.Perm (Fin n), 0 < chance μ {π | observe π = observe σ} →
      finiteTV (ProbabilityTheory.cond μ {π | observe π = observe σ})
        (uniformCompletion (observe σ)) ≤
          1 - Real.exp (-(m : ℝ) * (Real.exp (d * m) - 1) * (1 + Real.log n))

end LuceCycles.Statements
