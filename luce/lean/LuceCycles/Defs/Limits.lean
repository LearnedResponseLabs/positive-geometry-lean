-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Cycles
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace LuceCycles

/-- Section 2. The uniform probability law on the real interval `[0,1]`. -/
noncomputable def uniform01 : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- Section 2. The uniform law on the subtype of points in `[0,1]`. -/
noncomputable def uniformStick : Measure (Set.Icc (0 : ℝ) 1) :=
  uniform01.comap Subtype.val

/-- Section 2. The subtype uniform law is a probability law. -/
instance : IsProbabilityMeasure uniformStick where
  measure_univ := by
    have h : MeasurableEmbedding ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [uniformStick, Measure.comap_apply _ h.injective (fun _ hs => h.measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    rw [Set.image_univ, Subtype.range_coe_subtype]
    change uniform01 (Set.Icc (0 : ℝ) 1) = 1
    simp [uniform01, Real.volume_Icc]

/-- Section 2. The independent uniform inputs of the stick-breaking sequence. -/
noncomputable def stickInputs : Measure (ℕ → Set.Icc (0 : ℝ) 1) :=
  Measure.infinitePi fun _ => uniformStick

/-- Section 2. The remaining stick after the first `k` breaks. -/
noncomputable def stickRemaining (u : ℕ → Set.Icc (0 : ℝ) 1) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - (u j : ℝ))

/-- Section 2. The unranked GEM(1) stick weight at index `k`. -/
noncomputable def gemWeight (u : ℕ → Set.Icc (0 : ℝ) 1) (k : ℕ) : ℝ :=
  stickRemaining u k * (u k : ℝ)

/-- Section 2. The decreasing rearrangement of a nonnegative summable sequence.
The `k`-th coordinate is the supremum of minima over `k+1` distinct inputs. -/
noncomputable def decreasingRearrangement (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ⨆ e : Fin (k + 1) ↪ ℕ, ⨅ i : Fin (k + 1), x (e i)

/-- Section 2. The PD(1) law, by sorting the GEM(1) weights. -/
noncomputable def poissonDirichlet : Measure (ℕ → ℝ) :=
  stickInputs.map fun u => decreasingRearrangement (gemWeight u)

/-- Section 2. Ranked normalized cycle lengths as a sequence indexed from zero. -/
noncomputable def normalizedCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : ℝ :=
  (rankedLength σ j : ℝ) / n

/-- Section 2. The sum of the squared normalized cycle lengths. -/
noncomputable def cycleSquareSum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑' j, normalizedCycles σ j ^ 2

/-- Section 2. Weak convergence to a law by bounded continuous test functions.
For laws carried by the mass-one ranked simplex, the ambient product topology
induces its ℓ¹ topology. -/
def WeakLimit {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (laws : ℕ → Measure α) (target : Measure α) : Prop :=
  ∀ f : α →ᵇ ℝ,
    Tendsto (fun k => ∫ x, f x ∂laws k) atTop (𝓝 (∫ x, f x ∂target))

/-- Section 2. Exclusion of all subsequences converging in distribution to the given law. -/
def NoWeakSubsequence {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (laws : ℕ → Measure α) (target : Measure α) : Prop :=
  ∀ ϕ : ℕ → ℕ, StrictMono ϕ → ¬ WeakLimit (laws ∘ ϕ) target

/-- Section 2. The normalized cycle laws along a sequence of slopes at positive sizes. -/
noncomputable def rankedCycleLaws (a : Arrangement) (d : ℕ → ℝ) (k : ℕ) :
    Measure (ℕ → ℝ) :=
  (permLaw (k + 1) a (d (k + 1))).map normalizedCycles

/-- Sections 2–11. A sequence of events holds with probability tending to one. -/
def WithHighProbability {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (E : (k : ℕ) → Set (Ω k)) : Prop :=
  Tendsto (fun k => chance (μ k) (E k)) atTop (𝓝 1)

/-- Sections 2–13. Real-valued statistics on varying probability spaces converge in probability. -/
def InProbability {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (X : (k : ℕ) → Ω k → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun k => chance (μ k) {ω | ε < |X k ω - x|}) atTop (𝓝 0)

/-- Sections 2, 3 and 4. Divergence to positive infinity in probability. -/
def DivergesInProbability {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (X : (k : ℕ) → Ω k → ℝ) : Prop :=
  ∀ M : ℝ, WithHighProbability μ (fun k => {ω | M < X k ω})

/-- Section 2. The limit of `n dₙ²`, allowing the positive infinite endpoint. -/
def ScaleLimit (d : ℕ → ℝ) (lam : ℝ≥0∞) : Prop :=
  Tendsto (fun k => ENNReal.ofReal (scaleAt d (k + 1))) atTop (𝓝 lam)

/-- Section 2. The threshold parameter diverges. -/
def AboveThreshold (d : ℕ → ℝ) : Prop :=
  Tendsto (positiveSizes (scaleAt d)) atTop atTop

/-- Sections 2 and 11. The above-threshold logarithmic scale for the longest cycle. -/
noncomputable def largestScale (n : ℕ) (d : ℝ) : ℝ :=
  (d ^ 2)⁻¹ * Real.log ((n : ℝ) * d ^ 2)

/-- Section 2. The permutation laws along a sequence of slopes at positive sizes. -/
noncomputable def pathLaws (a : Arrangement) (d : ℕ → ℝ) (k : ℕ) :
    Measure (Equiv.Perm (Fin (k + 1))) :=
  permLaw (k + 1) a (d (k + 1))

end LuceCycles
