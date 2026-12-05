-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Preliminary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.Statements

/-- Lemma 3.1 (Exposure), lem:exposure. -/
def lem_exposure : Prop := by
  classical
  exact ∀ (n : ℕ) (θ : Fin n → ℝ) (hθ : ∀ i, 0 < θ i),
      let μ := raceLaw θ
      letI := raceLaw_probability hθ
      (∀ (k : ℕ) (hk : k < n) (finishers : Fin k → Fin n),
        let seen := {t : Clocks n | prefixLabels hk.le t = finishers}
        0 < chance μ seen →
        ∀ i : Fin n, i ∉ Set.range finishers →
          given μ {t | finishingOrder t ⟨k, hk⟩ = i} seen =
            θ i / ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range finishers), θ j) ∧
      (∀ k : Fin n,
        let obs := fun t : Clocks n => (prefixLabels (k := k.val + 1) k.isLt t, cutoffTime k t)
        ∀ᵐ t ∂μ, conditionalLaw μ (residualVector k) obs t = residualLaw θ (obs t).1)

/-- Lemma 3.3, lem:bernoulli. -/
def lem_bernoulli : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (m : ℕ) (p : Fin m → Set.Icc (0 : ℝ) 1),
      let law := indicatorLaw p
      let μ := ∫ b, indicatorSum b ∂law
      let v := variance indicatorSum law
      (∀ a > (0 : ℝ), chance law {b | a ≤ |indicatorSum b - μ|} ≤
        if v = 0 then 0 else 2 * Real.exp (-c * min a (a ^ 2 / v))) ∧
      ∀ u > μ, chance law {b | u ≤ indicatorSum b} ≤ (Real.exp 1 * μ / u) ^ u

/-- Lemma 3.4 (Rank centring), lem:centring. -/
def lem_centring : Prop :=
  ∃ A₀ : ℝ, ∀ (n : ℕ) (d u : ℝ) (arr : Arrangement),
    2 ≤ n → slopeRange d → 0 ≤ u → u ≤ span n d →
      |rankMean n arr d u - u / d| ≤ A₀ * width d ∧
      variance (rankCount u) (clocksLaw n arr d) ≤ A₀ * width d

/-- Proposition 3.5, prop:lag. -/
def prop_lag : Prop :=
  DivergesInProbability
    (fun k => permLaw ((k + 1) ^ 2) .fastFirst ((k + 1 : ℝ)⁻¹))
    (fun k σ =>
      let n := (k + 1) ^ 2
      ((k + 1 : ℝ)⁻¹) * (((n / 2 : ℕ) : ℝ) - lagLabel (n / 2) σ))

end LuceCycles.Statements
