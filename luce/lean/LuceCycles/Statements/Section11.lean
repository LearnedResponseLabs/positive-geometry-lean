-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Diagonal
import LuceCycles.Defs.Freezing

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.Statements

/-- Lemma 11.1 (Exponential frequency bound), lem:freq. -/
def lem_freq : Prop :=
  ∃ p : RegularParameters, p.Valid ∧ EncounterBounds p ∧ IrregularEnvelope p ∧
    ∀ δ > (0 : ℝ), ∃ w₀ cδ Cδ : ℝ, p.minWidth ≤ w₀ ∧ 0 < cδ ∧ 0 < Cδ ∧
      ∀ (m q N : ℕ) (d : ℝ) (f : SquareFiltration), slopeRange d → w₀ ≤ width d →
        1 ≤ N → RunInBulk p m q N d f →
        irregularTail p m q N d δ f ≤ Cδ * Real.exp (-cδ * N / width d ^ 2)

/-- Lemma 11.2 (Directional tails), lem:directional. -/
def lem_directional : Prop :=
  ∃ w₁ a C : ℝ, 0 < w₁ ∧ 0 < a ∧ 0 < C ∧
    ∀ (m : ℕ) (d : ℝ), 2 ≤ m → slopeRange d → w₁ ≤ width d →
      DirectionalBounds (permLaw m .fastFirst d) id index (width d) a C ∧
      DirectionalBounds (twoCopies m d) (fun uv => twoColour uv.1 uv.2)
        (index ∘ layer) (width d) a C

/-- Lemma 11.3 (Exponential tails at bounded width), lem:bounded-tails. -/
def lem_bounded_tails : Prop :=
  ∀ wStar : ℝ, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    (∀ (n : ℕ) (d : ℝ), 2 ≤ n → slopeRange d → 1 ≤ width d → width d ≤ wStar →
      (∀ (q H : ℕ), 1 ≤ q → q + H ≤ n →
        chance (permLaw n .fastFirst d)
          {σ | ∀ j : ℕ, q ≤ j → j < q + H → ¬ preserves σ (initialLabels n j)}
          ≤ C * Real.exp (-a * H)) ∧
      (∀ (q H : ℕ), 1 ≤ q → q + H ≤ n / 2 + 1 →
        chance (permLaw n .fastLast d)
          {σ | ∀ j : ℕ, q ≤ j → j < q + H → ¬ preserves σ (foldedLabels n j)}
          ≤ C * Real.exp (-a * H)) ∧
      (∀ (q H : ℕ), 1 ≤ q → q + H ≤ n →
        chance (twoCopies n d)
          {uv | ∀ j : ℕ, q ≤ j → j < q + H →
            ¬ (preserves uv.1 (initialLabels n j) ∧ preserves uv.2 (finalLabels n j))}
          ≤ C * Real.exp (-a * H))) ∧
    ∃ aDir CDir : ℝ, 0 < aDir ∧ 0 < CDir ∧
      ∀ (m : ℕ) (d : ℝ), 2 ≤ m → slopeRange d → 1 ≤ width d → width d ≤ wStar →
        DirectionalBounds (permLaw m .fastFirst d) id index (width d) aDir CDir ∧
        DirectionalBounds (twoCopies m d) (fun uv => twoColour uv.1 uv.2)
          (index ∘ layer) (width d) aDir CDir

/-- Proposition 11.4 (The frozen side), prop:frozen. -/
def prop_frozen : Prop :=
  (∀ (n : ℕ) (d : ℝ) (arr : Arrangement), 0 < n → 0 < d →
    chance (permLaw n arr d) {σ | σ ≠ frozenPermutation n arr} ≤ freezingErrorSum n d ∧
    freezingErrorSum n d ≤ n * Real.exp (-d) / (1 - Real.exp (-d))) ∧
  (∀ (d : ℕ → ℝ) (arr : Arrangement), (∀ n : ℕ, 0 < n → 0 < d n) →
    Tendsto (positiveSizes (fun n : ℕ => d n - Real.log n)) atTop atTop →
    WithHighProbability (pathLaws arr d) (fun k => {σ | σ = frozenPermutation (k + 1) arr})) ∧
  (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ (n : ℕ) (d t : ℝ) (arr : Arrangement), 0 < n → 1 ≤ d → 0 < t →
      chance (permLaw n arr d) {σ | t < (largestCycle σ : ℝ)} ≤ A * n * Real.exp (-a * t)) ∧
  (∃ C : ℝ, ∀ arr : Arrangement,
    Tendsto (fun k : ℕ => ⨆ d : Set.Ici (1 : ℝ),
      chance (permLaw (k + 1) arr d)
        {σ | C * Real.log (k + 1) < (largestCycle σ : ℝ)}) atTop (𝓝 0)) ∧
  (∀ (arr : Arrangement) (ε : ℝ), 0 < ε →
    Tendsto (fun k : ℕ => ⨆ d : Set.Ici (1 : ℝ),
      chance (permLaw (k + 1) arr d)
        {σ | ε * (k + 1) < (largestCycle σ : ℝ)}) atTop (𝓝 0)) ∧
  (∀ (n : ℕ) (d : ℝ) (arr : Arrangement), 0 < n → 0 < d →
    let q := Real.exp (-d)
    chance (permLaw n arr d) {σ | σ = frozenPermutation n arr} = freezingProduct n q ∧
    freezingProduct n q = 1 / qFactorial n q ∧
    chance (mallowsLaw n q) {1} = 1 / qFactorial n q) ∧
  (∀ (x : ℝ) (arr : Arrangement),
    Tendsto (fun k : ℕ =>
      chance (permLaw (k + 1) arr (Real.log (k + 1) + x))
        {σ | σ = frozenPermutation (k + 1) arr}) atTop (𝓝 (standardGumbelCDF x))) ∧
  (∀ (k : ℕ) (E : Clocks (k + 1)) (d : ℝ), (∀ i, 0 < E i) → 0 < d →
    Function.Injective (temperatureClocks .fastFirst d E) →
    (rankMap (temperatureClocks .fastFirst d E) = 1 ↔ freezingThreshold E < d)) ∧
  (∀ x : ℝ, Tendsto (fun k : ℕ => chance (temperatureNoise (k + 1))
    {E | freezingThreshold E - Real.log (k + 1) ≤ x}) atTop (𝓝 (standardGumbelCDF x)))

/-- Lemma 11.5 (Logarithmic lower bound at bounded width), lem:lb-bounded. -/
def lem_lb_bounded : Prop :=
  ∀ wStar : ℝ, ∃ αStar > (0 : ℝ),
    ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d →
      (∀ n : ℕ, 0 < n → 1 ≤ width (d n) ∧ width (d n) ≤ wStar) →
      WithHighProbability (pathLaws arr d)
        (fun k => {σ | αStar * largestScale (k + 1) (d (k + 1)) ≤ (largestCycle σ : ℝ)})

/-- Lemma 11.6 (Local comparison), lem:local. -/
def lem_local : Prop :=
  ∃ C₄ c C : ℝ, 0 < C₄ ∧ 0 < c ∧ 0 < C ∧
    ∀ (n q₀ q h : ℕ) (d : ℝ), 2 ≤ n → slopeRange d → q₀ + q ≤ n →
      C₄ * width d ≤ (h : ℝ) → (h : ℝ) < (q : ℝ) / 2 →
      chance (clocksLaw n .fastFirst d)
        {t | ∃ j : Fin n, q₀ + h + 1 ≤ index j ∧ index j ≤ q₀ + q - h ∧
          let i := finishingOrder t j
          ¬ (q₀ < index i ∧ index i ≤ q₀ + q ∧ localRank t q₀ q i = index j)}
        ≤ C * width d * Real.exp (-c * h / width d) + C * Real.exp (-c * h)

/-- Lemma 11.7 (Order $d^{-2}$), lem:lb-w2. -/
def lem_lb_w2 : Prop :=
  ∃ a₀ > (0 : ℝ), ∀ (d : ℕ → ℝ) (arr : Arrangement), slopeSequence d → AboveThreshold d →
    WithHighProbability (pathLaws arr d)
      (fun k => {σ | a₀ * ((d (k + 1)) ^ 2)⁻¹ ≤ (largestCycle σ : ℝ)})

/-- Hypothesis 11.8 (Local long cycles), hyp:local. -/
def hyp_local : Prop :=
  ∃ aH bH BH CH w₂ : ℝ, ∀ arr : Arrangement, LocalCycleBound arr aH bH BH CH w₂

/-- Proposition 11.9, prop:reduction. -/
def prop_reduction : Prop :=
  ∀ arr : Arrangement, LocalLongCycles arr → ∃ a' > (0 : ℝ),
    ∀ d : ℕ → ℝ, slopeSequence d →
      Tendsto (positiveSizes d) atTop (𝓝 0) → AboveThreshold d →
      WithHighProbability (pathLaws arr d)
        (fun k => {σ | a' * largestScale (k + 1) (d (k + 1)) ≤ (largestCycle σ : ℝ)})

end LuceCycles.Statements
