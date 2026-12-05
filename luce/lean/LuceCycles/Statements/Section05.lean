-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Bins

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.Statements

/-- Lemma 5.1 (Bin estimates), lem:bins. -/
def lem_bins : Prop :=
  ∃ c C A₁ c₁ W : ℝ, 0 < c ∧ 0 < C ∧ 0 < A₁ ∧ 0 < c₁ ∧ Real.exp 2 ≤ W ∧
    (∀ (n : ℕ) (d : ℝ) (arr : Arrangement), 2 ≤ n → slopeRange d →
      let D := span n d
      let w := width d
      let X : ℝ := suffixIndex w
      let μ := clocksLaw n arr d
      let m := binMean n arr d
      20 ≤ D → W ≤ w →
      (∀ I, ValidBin D w I → (I = .early ∨ ∃ h h', I = .log h h') →
        c * w ≤ m I ∧ m I ≤ C * w) ∧
      (∀ x : ℕ, 1 ≤ x → x < suffixIndex w →
        c * w * Real.exp (-(x : ℝ)) / x ≤ m (.late x) ∧
        m (.late x) ≤ C * w * Real.exp (-(x : ℝ)) / x ∧
        c * Real.sqrt w / Real.log w ≤ m (.late x)) ∧
      m .suffix ≤ C * w * Real.exp (-X) / X ∧
      (∀ I, ValidBin D w I → I ≠ .suffix →
        ∃ J : Set (Fin n), Set.OrdConnected J ∧ c * m I ≤ (J.ncard : ℝ) ∧
          chance μ {t | ∃ j ∈ J, orderedTime t j ∉ binTimes D w I} ≤
            C * Real.exp (-c * m I) ∧
          ∀ j ∈ J, BinRankRange d A₁ I j) ∧
      (∀ H > (0 : ℝ),
        (∀ (t : Clocks n) (i : Fin n),
          t i ∈ binTimes D w .suffix → RevisedExceptionalIn arr d H .suffix t i) ∧
        (1 ≤ H → ∀ (t : Clocks n) (i : Fin n), ¬ RevisedExceptionalIn arr d H .early t i) ∧
        (1 ≤ H → ∀ layout : Set TimeBin, (∀ I ∈ layout, ValidBin D w I) →
          (∀ t > (0 : ℝ), ∃! I, I ∈ layout ∧ t ∈ binTimes D w I) →
          (∀ i : Fin n,
            chance μ {t | ∃ I ∈ layout, I ≠ .suffix ∧ RevisedExceptionalIn arr d H I t i} ≤
              Real.exp (-c₁ * H)) ∧
          (∫ t, (Set.ncard {i : Fin n | t i ∈ binTimes D w .suffix ∨
            ∃ I ∈ layout, RevisedExceptionalIn arr d H I t i} : ℝ) / n ∂μ) ≤
              Real.exp (-c₁ * H) + C * w * Real.exp (-X) / (X * n)))) ∧
    (∀ δ > (0 : ℝ), ∃ H₀ cδ Cδ : ℝ, 0 < H₀ ∧ 0 < cδ ∧ 0 < Cδ ∧
    ∀ (n : ℕ) (d : ℝ) (arr : Arrangement) (H : ℝ) (I : TimeBin),
      2 ≤ n → slopeRange d → 20 ≤ span n d → W ≤ width d → H₀ ≤ H →
      ValidBin (span n d) (width d) I → I ≠ .suffix →
      let m := binMean n arr d I
      chance (clocksLaw n arr d)
        {t | δ * m < (Set.ncard {i | RevisedExceptionalIn arr d H I t i} : ℝ)} ≤
          Cδ * Real.exp (-cδ * m))

/-- Lemma 5.2 (Abundant external slots), lem:external. -/
def lem_external : Prop :=
  ∃ H₀ c W : ℝ, 0 < H₀ ∧ 0 < c ∧ Real.exp 2 ≤ W ∧
    ∃ good : (n : ℕ) → Arrangement → ℝ → ℝ → (ℕ → Bool) →
      Set (Clocks n × (Fin n → ℕ) × PartialGraph n),
    (∀ n arr d H order, 2 ≤ n → slopeRange d → 20 ≤ span n d → W ≤ width d → H₀ ≤ H →
      MeasurableSet (good n arr d H order) ∧
      ∀ t : Clocks n, exceptionalBinObservation arr d H order t ∈ good n arr d H order →
        ∀ b I, (binOrder (span n d) (width d) order)[b]? = some I →
          b + 1 < (binOrder (span n d) (width d) order).length →
            c * binMean n arr d I ≤ (externalCountInBin arr d H order t b : ℝ)) ∧
    (∀ (d H : ℕ → ℝ) (arr : Arrangement) (orders : ℕ → ℕ → Bool),
      slopeSequence d → Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0) →
      (∀ᶠ k : ℕ in atTop, 20 ≤ span (k + 1) (d (k + 1)) ∧
        W ≤ width (d (k + 1)) ∧ H₀ ≤ H (k + 1)) →
      WithHighProbability (fun k => clocksLaw (k + 1) arr (d (k + 1)))
        (fun k => {t | exceptionalBinObservation arr (d (k + 1)) (H (k + 1)) (orders k) t ∈
          good (k + 1) arr (d (k + 1)) (H (k + 1)) (orders k)}))

/-- Proposition 5.3, prop:central. -/
def prop_central : Prop :=
  ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d →
    Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0) →
    ∃ (bins : ℕ → ℝ → ℕ)
      (plan : (k : ℕ) → ℕ → ExposureView (k + 1) → ExposureQuery (k + 1)),
      (∀ k, Measurable (bins k) ∧
        ∀ b, Set.OrdConnected {t : ℝ | 0 < t ∧ bins k t = b}) ∧
      let μ := fun k => exposureLaw (k + 1) arr (d (k + 1))
      let obs := fun k => runExposure (bins k) (plan k)
      let graph := fun k sample => (obs k sample).2.2.2
      (∀ k, Measurable (obs k)) ∧ WeightedHypotheses μ graph ∧
      (∀ k, ∀ᵐ sample ∂μ k,
        rankMap sample.1 ∈ completions (graph k sample) ∧
        Set.BijOn (rankMap sample.1) {i | FreeLabel (graph k sample) i}
          {j | FreeSlot (graph k sample) j}) ∧
      InProbability μ (fun k => completionDistance (μ k) (rankMap ∘ Prod.fst) (graph k) (graph k)) 0 ∧
      MarksStayOpen μ graph

end LuceCycles.Statements
