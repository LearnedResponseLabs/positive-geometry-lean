-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Layers
import LuceCycles.Defs.Matching
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Sections 1.1 and 3.3. Positive rates give a probability measure on clock vectors. -/
theorem raceLaw_probability {n : ℕ} {θ : Fin n → ℝ} (h : ∀ i, 0 < θ i) :
    IsProbabilityMeasure (raceLaw θ) := by
  letI : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i =>
    isProbabilityMeasure_expMeasure (h i)
  unfold raceLaw
  infer_instance

/-- Section 3.1. The normalized geometric race has strictly positive rates. -/
instance {n : ℕ} {a : Arrangement} {d : ℝ} : IsProbabilityMeasure (clocksLaw n a d) :=
  raceLaw_probability fun _ => Real.exp_pos _

/-- Section 3.3. Observe only the ordered labels of the first `k` finishers. -/
noncomputable def prefixLabels {n k : ℕ} (h : k ≤ n) (t : Clocks n) (i : Fin k) : Fin n :=
  finishingOrder t (i.castLE h)

/-- Section 3.3. The race cutoff time at a positive rank. -/
noncomputable def cutoffTime {n : ℕ} (k : Fin n) (t : Clocks n) : ℝ :=
  orderedTime t k

/-- Section 3.3. Coordinates of the residual clock vector used after observing the prefix. -/
noncomputable def residualVector {n : ℕ} (k : Fin n) (t : Clocks n) : Clocks n :=
  fun i => if k < rankMap t i then t i - cutoffTime k t else 0

/-- Section 3.3. The independent residuals, padded by zero on the finished labels. -/
noncomputable def residualLaw {n k : ℕ} (θ : Fin n → ℝ) (seen : Fin k → Fin n) :
    Measure (Clocks n) := by
  classical
  exact Measure.pi fun i => if i ∈ Set.range seen then Measure.dirac 0 else expMeasure (θ i)

/-- Section 3.3. The sum of a finite independent family of indicators. -/
def indicatorSum {m : ℕ} (b : Fin m → Bool) : ℝ := ∑ i, if b i then 1 else 0

/-- Section 3.3. A product of Bernoulli laws, with separate success parameters. -/
noncomputable def indicatorLaw {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) :
    Measure (Fin m → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false (p i)

/-- Section 3.4, display (F). Expected rank count at log-time `u`. -/
noncomputable def rankMean (n : ℕ) (a : Arrangement) (d u : ℝ) : ℝ :=
  ∑ i : Fin n, (1 - Real.exp (-Real.exp (u - eta a d i)))

/-- Section 3.4. The realized count of clocks finished by log-time `u`. -/
noncomputable def rankCount {n : ℕ} (u : ℝ) (t : Clocks n) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i => t i ≤ Real.exp u).card : ℝ)

/-- Section 3.5. The one-based label of the first unexposed row after `k` finishers. -/
noncomputable def lagLabel {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  sInf {j : ℕ | ∃ i : Fin n, j = index i ∧ k < index (σ i)}

end LuceCycles
