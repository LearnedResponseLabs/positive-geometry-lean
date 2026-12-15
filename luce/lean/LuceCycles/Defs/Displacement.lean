-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Profiles
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.Moments.Variance

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators BoundedContinuousFunction Topology

namespace LuceCycles

/-- Proposition 11.4. The independent standard exponential inputs
reused as the slope varies. -/
noncomputable def temperatureNoise (n : ℕ) : Measure (Clocks n) :=
  raceLaw (fun _ => 1)

/-- Proposition 11.4. The clock vector reconstructed from fixed
exponential inputs by multiplying by inverse rates. -/
noncomputable def temperatureClocks {n : ℕ} (arr : Arrangement) (d : ℝ)
    (E : Clocks n) : Clocks n :=
  fun i => Real.exp (eta arr d i) * E i

/-- For the displacement of a bulk label. Signed label displacement D_i = σ(i) - i. -/
def displacement {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ((σ i).val : ℝ) - i.val

/-- For the displacement of a bulk label. The uncentered log-exponential law of G. -/
noncomputable def logExponentialLaw : Measure ℝ :=
  (expMeasure 1).map Real.log

/-- For the displacement of a bulk label. The variance of G and the Luce variance-scale
constant. -/
noncomputable def luceVarianceConstant : ℝ := Real.pi ^ 2 / 6

/-- For the empirical displacement variance. The mean squared displacement multiplied by d². -/
noncomputable def scaledSquaredDisplacement {n : ℕ} (d : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (d ^ 2 / n) * ∑ i, displacement σ i ^ 2

/-- Theorem 2.10. The ranked subprobability simplex, in the coordinate topology. -/
def rankedSubprobabilitySimplex : Set (ℕ → ℝ) :=
  {x | Antitone x ∧ (∀ j, 0 ≤ x j) ∧ Summable x ∧ ∑' j, x j ≤ 1}

/-- For the critical-window comparison with Mallows laws. The raw parameter n/s² with the Luce
asymptotic variance. -/
noncomputable def luceWindowParameter (n : ℕ) (d : ℝ) : ℝ :=
  n * d ^ 2 / luceVarianceConstant

/-- For the critical-window comparison with Mallows laws. The raw parameter n/s² with the Mallows
asymptotic variance. -/
noncomputable def mallowsWindowParameter (n : ℕ) (δ : ℝ) : ℝ :=
  n * δ ^ 2 / (Real.pi ^ 2 / 3)

/-- For the critical-window comparison with Mallows laws. Ranked lengths of a Mallows draw at q =
exp(-δ), with precomposition by reversal in the reversed model. -/
noncomputable def rankedMallowsLaws (reversed : Bool) (δ : ℕ → ℝ) (k : ℕ) :
    Measure (ℕ → ℝ) :=
  (mallowsLaw (k + 1) (Real.exp (-δ (k + 1)))).map
    (fun σ => normalizedCycles (if reversed then Fin.revPerm.trans σ else σ))

/-- For the critical-window comparison with Mallows laws. One-sided or large-parameter weak
convergence of the family. -/
def windowLawLimit (laws : ℝ → Measure (ℕ → ℝ)) (l : Filter ℝ)
    (target : Measure (ℕ → ℝ)) : Prop :=
  ∀ f : (ℕ → ℝ) →ᵇ ℝ,
    Tendsto (fun τ => ∫ x, f x ∂laws τ) l (𝓝 (∫ x, f x ∂target))

end LuceCycles
