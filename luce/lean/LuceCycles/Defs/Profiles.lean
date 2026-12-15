-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Limits
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace LuceCycles

/-- TV and excedances note, Section 2. The arithmetic mean of the score vector. -/
noncomputable def scoreMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i, a i) / n

/-- TV and excedances note, Section 2. Population variance of the score vector. -/
noncomputable def scoreVariance {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i, (a i - scoreMean a) ^ 2) / n

/-- TV and excedances note, Section 2. The linear fast-last score profile (Section 1.1 of the
cycles paper). -/
noncomputable def linearScores {n : ℕ} (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) / n

/-- TV and excedances note, Section 2. The distance from the finishing-order law to the uniform law.
-/
noncomputable def plDistance {n : ℕ} (a : Fin n → ℝ) (β : ℝ) : ℝ :=
  finiteTV (plLaw (fun i => Real.exp (β * a i))) (uniformFinite (Equiv.Perm (Fin n)))

/-- TV and excedances note, Section 2. The standard normal cumulative distribution function `Φ`. -/
noncomputable def normalCDF (t : ℝ) : ℝ :=
  chance (gaussianReal 0 1) (Set.Iic t)

/-- TV and excedances note, Section 2. The inverse-temperature scale for the total-variation
profile. -/
noncomputable def tvScale (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  β n * Real.sqrt n

/-- TV and excedances note, Proposition 4.1. Inversions of a permutation of the ordered labels. -/
def inversions {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1)).card

/-- TV and excedances note, Proposition 4.1. The finite Mallows law with masses proportional to
`q^inv`. -/
noncomputable def mallowsLaw (n : ℕ) (q : ℝ) : Measure (Equiv.Perm (Fin n)) :=
  let Z := ∑ π : Equiv.Perm (Fin n), q ^ inversions π
  ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (q ^ inversions π / Z) • Measure.dirac π

/-- TV and excedances note, Section 3. The fraction of labels that finish at a rank above their own
label. -/
noncomputable def excedanceFraction {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => i < σ i).card : ℝ) / n

/-- TV and excedances note, Theorem 3.1. The Bernoulli success probability in `A∞(g)`, indexed from
zero. -/
noncomputable def excedanceP (d g : ℝ) (j : ℕ) : ℝ :=
  1 - Real.exp (-Real.exp (g - d * ((j : ℝ) + 1)))

/-- TV and excedances note, Theorem 3.1. The Bernoulli success probability in `B∞(g)`, indexed from
zero. -/
noncomputable def excedanceQ (d g : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-Real.exp (g + d * ((j : ℝ) + 1)))

/-- TV and excedances note, Theorem 3.1. A count of independent Bernoulli successes from uniform
inputs. The extended sum keeps this total even on the null set of infinitely many successes. -/
noncomputable def bernoulliCount (p : ℕ → ℝ) (u : ℕ → Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ∑' j, if (u j : ℝ) < p j then (1 : ℝ≥0∞) else 0

/-- TV and excedances note, Theorem 3.1. The limiting excedance fraction for the fast-first
arrangement. -/
noncomputable def excedanceProfile (d : ℝ) : ℝ :=
  ∫ g : ℝ, Real.exp (g - Real.exp g) *
    chance (stickInputs.prod stickInputs)
      {uv | bernoulliCount (excedanceQ d g) uv.2 < bernoulliCount (excedanceP d g) uv.1}

end LuceCycles
