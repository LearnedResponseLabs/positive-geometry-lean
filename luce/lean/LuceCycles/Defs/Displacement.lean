-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Profiles
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators BoundedContinuousFunction Topology

namespace LuceCycles

/-- Sections 11.4 and 14.5. The independent standard exponential inputs
reused as the slope varies. -/
noncomputable def temperatureNoise (n : ℕ) : Measure (Clocks n) :=
  raceLaw (fun _ => 1)

/-- Sections 11.4 and 14.5. The clock vector reconstructed from fixed
exponential inputs by multiplying by inverse rates. -/
noncomputable def temperatureClocks {n : ℕ} (arr : Arrangement) (d : ℝ)
    (E : Clocks n) : Clocks n :=
  fun i => Real.exp (eta arr d i) * E i

/-- Section 14.5. Signed label displacement D_i = σ(i) - i. -/
def displacement {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ((σ i).val : ℝ) - i.val

/-- Section 14.5. The uncentered log-exponential law of G. -/
noncomputable def logExponentialLaw : Measure ℝ :=
  (expMeasure 1).map Real.log

/-- Section 14.5. The variance of G and the Luce variance-scale constant. -/
noncomputable def luceVarianceConstant : ℝ := Real.pi ^ 2 / 6

/-- Section 14.6. The mean squared displacement multiplied by d². -/
noncomputable def scaledSquaredDisplacement {n : ℕ} (d : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (d ^ 2 / n) * ∑ i, displacement σ i ^ 2

/-- Section 14.8. The ranked subprobability simplex, in the coordinate topology. -/
def rankedSubprobabilitySimplex : Set (ℕ → ℝ) :=
  {x | Antitone x ∧ (∀ j, 0 ≤ x j) ∧ Summable x ∧ ∑' j, x j ≤ 1}

/-- Observation 14.7. The raw parameter n/s² with the Luce asymptotic variance. -/
noncomputable def luceWindowParameter (n : ℕ) (d : ℝ) : ℝ :=
  n * d ^ 2 / luceVarianceConstant

/-- Observation 14.7. The raw parameter n/s² with the Mallows asymptotic variance. -/
noncomputable def mallowsWindowParameter (n : ℕ) (δ : ℝ) : ℝ :=
  n * δ ^ 2 / (Real.pi ^ 2 / 3)

/-- Conjecture 14.8. Ranked lengths of a Mallows draw at q = exp(-δ),
with precomposition by reversal in the reversed model. -/
noncomputable def rankedMallowsLaws (reversed : Bool) (δ : ℕ → ℝ) (k : ℕ) :
    Measure (ℕ → ℝ) :=
  (mallowsLaw (k + 1) (Real.exp (-δ (k + 1)))).map
    (fun σ => normalizedCycles (if reversed then Fin.revPerm.trans σ else σ))

/-- Conjecture 14.8. One-sided or large-parameter weak convergence of the family. -/
def windowLawLimit (laws : ℝ → Measure (ℕ → ℝ)) (l : Filter ℝ)
    (target : Measure (ℕ → ℝ)) : Prop :=
  ∀ f : (ℕ → ℝ) →ᵇ ℝ,
    Tendsto (fun τ => ∫ x, f x ∂laws τ) l (𝓝 (∫ x, f x ∂target))

end LuceCycles
