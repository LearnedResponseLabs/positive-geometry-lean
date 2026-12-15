-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LuceCycles
/-- Sections 1 and 12. Finite permutation spaces carry the discrete measurable space. -/
instance permMeasurable {α : Type*} : MeasurableSpace (Equiv.Perm α) := ⊤

/-- Sections 1 and 12. Every event in the finite permutation space is measurable. -/
instance permDiscrete {α : Type*} : DiscreteMeasurableSpace (Equiv.Perm α) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Equiv.Perm α) ⊤)

/-- Section 1.1. The two arrangements of the monotone log rates. -/
inductive Arrangement
  | fastFirst
  | fastLast
  deriving DecidableEq

/-- Section 3.1. The log-time offset in the paper's time-normalized coordinates. -/
def eta {n : ℕ} (a : Arrangement) (d : ℝ) (i : Fin n) : ℝ :=
  match a with
  | .fastFirst => d * i.val
  | .fastLast => d * ((n : ℝ) - 1 - i.val)

/-- Section 3.1. The clock rate in the normalized time coordinates. -/
noncomputable def rate {n : ℕ} (a : Arrangement) (d : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-eta a d i)

/-- Section 3.1. The width of the shuffled region. -/
noncomputable def width (d : ℝ) : ℝ := d⁻¹

/-- Section 3.1. The span of the log-rates. -/
def span (n : ℕ) (d : ℝ) : ℝ := d * ((n : ℝ) - 1)

/-- Sections 1.1 and 3.1. A vector of clock times indexed by its labels. -/
abbrev Clocks (n : ℕ) := Fin n → ℝ

/-- Section 1.1. Independent exponential clocks with the indicated rates. -/
noncomputable def raceLaw {n : ℕ} (θ : Fin n → ℝ) : Measure (Clocks n) :=
  Measure.pi fun i => expMeasure (θ i)

/-- Section 3.1. The race law for the chosen arrangement and slope. -/
noncomputable def clocksLaw (n : ℕ) (a : Arrangement) (d : ℝ) : Measure (Clocks n) :=
  raceLaw (rate a d)

/-- Section 1.1. The finishing order, with clock ties broken by increasing label. -/
noncomputable def finishingOrder {n : ℕ} (t : Clocks n) : Equiv.Perm (Fin n) :=
  Tuple.sort t

/-- Sections 1.1 and 3.2. The label-to-rank map of the race. -/
noncomputable def rankMap {n : ℕ} (t : Clocks n) : Equiv.Perm (Fin n) :=
  (finishingOrder t).symm

/-- Section 3.2. The ordered time carried by a rank slot. -/
noncomputable def orderedTime {n : ℕ} (t : Clocks n) (j : Fin n) : ℝ :=
  t (finishingOrder t j)

/-- Section 1.1. Plackett–Luce mass of a specified finishing order. -/
noncomputable def plMass {n : ℕ} (θ : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∏ k : Fin n, θ (π k) / ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), θ (π j)

/-- Section 1.1. The finishing-order Plackett–Luce law given by its finite masses. -/
noncomputable def plLaw {n : ℕ} (θ : Fin n → ℝ) : Measure (Equiv.Perm (Fin n)) :=
  ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (plMass θ π) • Measure.dirac π

/-- Sections 1.1 and 2. The law of the label-to-rank map, using the inverse Plackett–Luce mass. -/
noncomputable def permLaw (n : ℕ) (a : Arrangement) (d : ℝ) :
    Measure (Equiv.Perm (Fin n)) :=
  ∑ σ : Equiv.Perm (Fin n), ENNReal.ofReal (plMass (rate a d) σ.symm) • Measure.dirac σ

/-- TV and excedances note, Sections 2 and 4, and throughout. The uniform law on a finite type. -/
noncomputable def uniformFinite (α : Type*) [MeasurableSpace α] : Measure α :=
  uniformOn Set.univ

/-- Throughout. A real-valued probability of an event. -/
noncomputable def chance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) : ℝ :=
  μ.real E

/-- Sections 3 and 4. Conditional probability for a discrete observation of positive mass. -/
noncomputable def given {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E observation : Set Ω) : ℝ :=
  chance μ (E ∩ observation) / chance μ observation

/-- Sections 4 and 12. Total-variation distance between two laws on a finite space. -/
noncomputable def finiteTV {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  (∑ x : α, |μ.real {x} - ν.real {x}|) / 2

/-- Sections 1 and 2. Slope hypothesis on the monotone temperature path. -/
def slopeRange (d : ℝ) : Prop := 0 < d ∧ d ≤ 1

/-- Section 2. The cycle-scale parameter `n d²` along a sequence of slopes. -/
def scaleAt (d : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) * (d n) ^ 2

/-- Section 2. The slope condition holds at every positive size. -/
def slopeSequence (d : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 < n → slopeRange (d n)

/-- Section 2. The family of positive sizes viewed as a sequence indexed from zero. -/
def positiveSizes {α : Type*} (f : ℕ → α) (k : ℕ) : α := f (k + 1)

end LuceCycles
