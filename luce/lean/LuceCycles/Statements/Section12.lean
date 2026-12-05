-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Profiles

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.Statements

/-- Theorem 2.1 (Total-variation profile) (TV and excedances note), thm:tv. -/
def thm_tv : Prop :=
  (∀ (a : (k : ℕ) → Fin (k + 1) → ℝ) (β : ℕ → ℝ) (v : ℝ),
    (∀ k i, a k i ∈ Set.Icc (0 : ℝ) 1) → (∀ n, 0 < n → 0 ≤ β n) →
    v ∈ Set.Icc (0 : ℝ) (1 / 4) →
    Tendsto (fun k => scoreVariance (a k)) atTop (𝓝 v) →
    (∀ lam ≥ (0 : ℝ),
      Tendsto (positiveSizes (tvScale β)) atTop (𝓝 lam) →
        Tendsto (fun k => plDistance (a k) (β (k + 1))) atTop
          (𝓝 (2 * normalCDF (lam * Real.sqrt v / 2) - 1))) ∧
    (0 < v → Tendsto (positiveSizes (tvScale β)) atTop atTop →
      Tendsto (fun k => plDistance (a k) (β (k + 1))) atTop (𝓝 1))) ∧
  (∀ β : ℕ → ℝ, (∀ n, 0 < n → 0 ≤ β n) →
    Tendsto (fun k => scoreVariance (linearScores (n := k + 1))) atTop (𝓝 (1 / 12)) ∧
    (∀ lam ≥ (0 : ℝ),
      Tendsto (positiveSizes (tvScale β)) atTop (𝓝 lam) →
        Tendsto (fun k => plDistance (linearScores (n := k + 1)) (β (k + 1))) atTop
          (𝓝 (2 * normalCDF (lam / (4 * Real.sqrt 3)) - 1))) ∧
    (Tendsto (positiveSizes (tvScale β)) atTop atTop →
      Tendsto (fun k => plDistance (linearScores (n := k + 1)) (β (k + 1))) atTop (𝓝 1)))

/-- Proposition 2.2 (Mallows) (TV and excedances note), prop:mallows-tv. -/
def prop_mallows_tv : Prop :=
  ∀ q : ℕ → ℝ,
    let scale := fun k : ℕ => Real.rpow (k + 1) (3 / 2) * (1 - q (k + 1))
    let distance := fun k : ℕ => finiteTV (mallowsLaw (k + 1) (q (k + 1)))
      (uniformFinite (Equiv.Perm (Fin (k + 1))))
    (∀ lam : ℝ, 0 ≤ lam → (∀ n, 0 < n → 0 < q n) →
      Tendsto scale atTop (𝓝 lam) →
      Tendsto distance atTop (𝓝 (2 * normalCDF (lam / 12) - 1))) ∧
    ((∀ n, 0 < n → 0 < q n ∧ q n < 1) →
      Tendsto scale atTop atTop → Tendsto distance atTop (𝓝 1))

end LuceCycles.Statements
