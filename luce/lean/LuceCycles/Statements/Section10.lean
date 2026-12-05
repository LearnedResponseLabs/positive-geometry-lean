-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.WindowStops
import LuceCycles.Defs.DustExposure

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LuceCycles.Statements

/-- Lemma 10.1 (Matching with deadlines), lem:deadlines. -/
def lem_deadlines : Prop :=
  ∀ (n : ℕ) (arr : Arrangement) (d : ℝ) (hn : 2 ≤ n), slopeRange d →
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let μ := deadlineLaw n arr d
    let σ := fun tx : DeadlineSample n => rankMap tx.1
    (∀ᵐ tx ∂μ, conditionalLaw μ σ deadlineObservation tx =
      uniformOn {π | respectsDeadlines (deadlinesFrom (deadlineObservation tx)) π}) ∧
    ∀ (part : Fin n → ℕ) (tieOrder : Equiv.Perm (Fin n)),
      let observe := fun tx => (deadlineObservation tx, allottedPart part (σ tx))
      ∀ᵐ tx ∂μ,
        let (times, rows) := observe tx
        let b := deadlinesFrom times
        let ν := conditionalLaw μ σ observe tx
        let admissible := deadlineCompletions b part rows (emptyGraph n)
        iIndepFun (partMatching part) ν ∧
        (∀ p : ℕ, ν.map (partMatching part p) = uniformOn (partMatching part p '' admissible)) ∧
        (∀ j : Fin n,
          let G := previousRanks part j (σ tx)
          let obsG := fun sample => (observe sample, previousRanks part j (σ sample))
          conditionalLaw μ (fun sample => (σ sample).symm j) obsG tx =
            uniformOn (eligibleRows b rows G (part j) (index j))) ∧
        (∀ i : Fin n,
          let G := previousRows b rows tieOrder i (σ tx)
          let obsG := fun sample => (observe sample, previousRows
            (deadlinesFrom (observe sample).1) (observe sample).2 tieOrder i (σ sample))
          conditionalLaw μ (fun sample => σ sample i) obsG tx =
            uniformOn (eligibleRanks part G (rows i) (b i)))

/-- Lemma 10.2 (The exact switch), lem:switch. -/
def lem_switch : Prop :=
  ∀ (n : ℕ) (b part rows : Fin n → ℕ) (G : PartialGraph n)
    (fixed : Option (Fin n × Fin n)) (h₁ h₂ : Fin n),
    let observed := match fixed with
      | none => G
      | some (i, j) => combineGraphs G ⟨fun u => if u = i then some j else none⟩
    let S := deadlineCompletions b part rows observed
    S.Nonempty →
    (∀ i j, fixed = some (i, j) → FreeLabel G i ∧ FreeSlot G j) →
    FreeLabel observed h₁ → FreeLabel observed h₂ → ¬ SameComponent G h₁ h₂ →
    rows h₁ = rows h₂ →
    (∀ j, part j = rows h₁ → FreeSlot observed j → index j ≤ b h₁ ∧ index j ≤ b h₂) →
      chance (uniformOn S) {π | π.SameCycle h₁ h₂} = 1 / 2

/-- Lemma 10.3 (Several eligible paths), lem:multiswitch. -/
def lem_multiswitch : Prop :=
  ∀ (n r : ℕ) (b part rows : Fin n → ℕ) (G : PartialGraph n)
    (fixed : Option (Fin n × Fin n)) (heads : Fin r → Fin n) (p : ℕ),
    let observed := match fixed with
      | none => G
      | some (i, j) => combineGraphs G ⟨fun u => if u = i then some j else none⟩
    let S := deadlineCompletions b part rows observed
    S.Nonempty →
    (∀ i j, fixed = some (i, j) → FreeLabel G i ∧ FreeSlot G j) →
    (∀ i, FreeLabel observed (heads i) ∧ rows (heads i) = p) →
    (∀ i j, i ≠ j → ¬ SameComponent G (heads i) (heads j)) →
    (∀ j, part j = p → FreeSlot observed j → ∀ i, index j ≤ b (heads i)) →
    let μ := uniformOn S
    (∀ σ ∈ S, Function.Bijective (nextMarkedPath σ heads)) ∧
    μ.map (fun σ => nextMarkedPath σ heads) =
      (uniformFinite (Equiv.Perm (Fin r))).map (fun (π : Equiv.Perm (Fin r)) i => π i) ∧
    ∀ (k : ℕ) (block : Fin r → Fin k), Function.Surjective block →
      chance μ {σ | ∀ i j, σ.SameCycle (heads i) (heads j) ↔ block i = block j} =
        (∏ l : Fin k, ((Set.ncard {i | block i = l} - 1).factorial : ℝ)) / r.factorial

/-- Lemma 10.4 (Clock estimates), lem:clocks. -/
def lem_clocks : Prop :=
  ∃ A₂ B₁ K C c' : ℝ, 0 < A₂ ∧ 0 < B₁ ∧ 0 < K ∧ 0 < C ∧ 0 < c' ∧
    WindowClockEstimatesWith NoTiesDeadlineClause A₂ B₁ K C c'

/-- Lemma 10.5 (Supply of singletons), lem:supply. -/
def lem_supply : Prop :=
  ∃ A₂ B₁ K C c' p₀ : ℝ, 0 < A₂ ∧ 0 < B₁ ∧ 0 < K ∧ 0 < C ∧ 0 < c' ∧ 0 < p₀ ∧
    WindowClockEstimates A₂ B₁ K C c' ∧ SupplyEstimate K p₀

/-- Lemma 10.6 (Two marked paths), lem:twopaths. -/
def lem_twopaths : Prop :=
  ∃ A₂ B₁ K C c' p₀ : ℝ, 0 < A₂ ∧ 0 < B₁ ∧ 0 < K ∧ 0 < C ∧ 0 < c' ∧ 0 < p₀ ∧
    WindowClockEstimates A₂ B₁ K C c' ∧ SupplyEstimate K p₀ ∧
    ∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
      ∃ error : ℕ → ℝ, (∀ k, 0 ≤ error k) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ (k : ℕ) (v₁ v₂ : Fin (k + 1)) (s₁ s₂ : ℕ),
        let n := k + 1
        let dₙ := d n
        let R := windowR K dₙ
        let N : ℕ := ⌊Real.rpow (width dₙ) (19 / 10)⌋₊
        windowCoordinate arr v₁ = some s₁ → windowCoordinate arr v₂ = some s₂ →
        s₂ < s₁ → s₂ + 3 * R < s₁ → SupplyRange arr n R s₁ →
        (∀ j : ℤ, (s₂ : ℤ) - R - N ≤ j → j ≤ (s₂ : ℤ) + R → SupplyRange arr n R j) →
        let μ := deadlineLaw n arr dₙ
        let closed := {tx | ClosedComponent (graphAtCut arr (s₂ + R) tx) v₁}
        chance μ {tx | (rankMap tx.1).SameCycle v₁ v₂} ≤
          (1 / 2 : ℝ) * (1 - chance μ closed) + error k

/-- Proposition 10.7, prop:nocut. -/
def prop_nocut : Prop :=
  ∀ (d : ℕ → ℝ) (κ ε : ℝ), slopeSequence d →
    0 < κ → 0 < ε → ε < 1 / 4 →
    Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (κ ^ 2)) →
      WithHighProbability (pathLaws .fastFirst d)
        (fun k => {σ | ∀ q : ℕ, ε * (k + 1) ≤ (q : ℝ) →
          (q : ℝ) ≤ (1 - ε) * (k + 1) → ¬ preserves σ (initialLabels (k + 1) q)}) ∧
      WithHighProbability (pathLaws .fastLast d)
        (fun k => {σ | ∀ q : ℕ, ε * (k + 1) ≤ (q : ℝ) →
          (q : ℝ) ≤ (1 / 2 - ε) * (k + 1) → ¬ preserves σ (foldedLabels (k + 1) q)})

/-- Lemma 10.8 (Weighted completion), lem:nodust-completion. -/
def lem_nodust_completion : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) →
    ∀ t : ℝ, 0 ≤ t →
      (∫ σ, shortCycleWeight a t σ ∂uniformFinite (Equiv.Perm (Fin k))) ≤ t

/-- Lemma 10.9 (Completing matching parts), lem:nodust-parts. -/
def lem_nodust_parts : Prop :=
  ∀ (n r : ℕ) (G : PartialGraph n) (rows slots : Fin n → Option (Fin r)),
    IsMatchingPartition G rows slots →
    (matchingPartCompletions G rows slots).Nonempty →
    let ν := uniformOn (matchingPartCompletions G rows slots)
    ∀ t : ℝ, 0 ≤ t →
      (∫ σ, newlyCompletedMass G Finset.univ t σ ∂ν) ≤ r * t ∧
      ∀ (B : Finset (Fin n)) (μ : Measure (Equiv.Perm (Fin n))) (δ : ℝ),
        IsProbabilityMeasure μ → SupportedBy μ (completions G) → finiteTV μ ν ≤ δ →
        (∫ σ, newlyCompletedMass G B t σ ∂μ) ≤ r * t + B.card * δ

/-- Lemma 10.10 (Holding back, with other parts unexposed), lem:nodust-holdback. -/
def lem_nodust_holdback : Prop :=
  ∀ (n m k : ℕ) (G : PartialGraph n) (rows slots held : Finset (Fin n))
      (μ : Measure (Equiv.Perm (Fin n))) (K : ℝ), IsProbabilityMeasure μ →
    1 ≤ k → k ≤ m → held.card = k → slots.card = m → held ⊆ slots →
    (∀ i ∈ rows, FreeLabel G i) → (∀ j ∈ slots, FreeSlot G j) →
    SupportedBy μ {σ ∈ completions G | σ '' (rows : Set (Fin n)) = slots} →
    SwitchBound μ G rows slots K →
    ∀ ν, HoldbackOrderLaw μ ν →
      ∀ s, ¬ ClosedComponent G s →
        chance ν {sample | ∃ step ≤ m - k,
          ClosedComponent (holdbackPartHistory G slots held step sample) s} ≤ K / k

/-- Lemma 10.11 (External slots in a region), lem:nodust-external. -/
def lem_nodust_external : Prop :=
  ∃ H₀ w₀ C c : ℝ, 0 < H₀ ∧ 0 < w₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ (n Q q : ℕ) (arr : Arrangement) (d H : ℝ), slopeRange d →
      H₀ ≤ H → w₀ ≤ width d → DustLayout (span n d) Q → ValidDustRegion arr Q q →
      let μ := clocksLaw n arr d
      let obs := dustInitial (n := n) arr d H Q q
      ∃ Γ : Set (Clocks n × (Fin n → ℕ) × PartialGraph n), MeasurableSet Γ ∧
        chance μ (obs ⁻¹' Γ)ᶜ ≤ C * (span n d / Q + 1) * Real.exp (-c * width d) ∧
        ∀ᵐ t ∂μ, obs t ∈ Γ →
          ∀ b < dustUnitCount arr (span n d) Q, c * width d ≤ (dustExternalCount arr d H Q q b t : ℝ)

/-- Lemma 10.12 (Reduction to residual matchings), lem:nodust-residual. -/
def lem_nodust_residual : Prop :=
  ∃ H₀ w₀ C c : ℝ, 0 < H₀ ∧ 0 < w₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ (n Q q : ℕ) (arr : Arrangement) (d H : ℝ), slopeRange d →
      H₀ ≤ H → w₀ ≤ width d → DustLayout (span n d) Q → ValidDustRegion arr Q q →
      let μ := clocksLaw n arr d
      let obs := dustInitial (n := n) arr d H Q q
      let G := dustResidualGraph (n := n) arr d H Q q
      let bound := dustResidualClosureBound C c (span n d) (width d) H Q
      (∀ᵐ t ∂μ,
        let (rows, slots) := dustResidualParts arr d H Q q t
        IsMatchingPartition (G t) rows slots) ∧
      ∃ Γ : Set (Clocks n × (Fin n → ℕ) × PartialGraph n), MeasurableSet Γ ∧
        chance μ (obs ⁻¹' Γ)ᶜ ≤ bound ∧
        (∀ i : Fin n, GoodDustLabel arr d Q q i →
          chance μ {t | ClosedComponent (G t) i ∨ obs t ∉ Γ} ≤ bound) ∧
        ∀ᵐ t ∂μ, obs t ∈ Γ →
          finiteTV (conditionalLaw μ rankMap (dustResidualObservation arr d H Q q) t)
            (dustResidualUniform arr d H Q q t) ≤ C * H * Real.rpow (width d) (-1 / 2 : ℝ)

/-- Lemma 10.13 (The dust bound), lem:nodust-bound. -/
def lem_nodust_bound : Prop :=
  ∃ H₀ w₀ C c : ℝ, 0 < H₀ ∧ 0 < w₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ (n Q : ℕ) (arr : Arrangement) (d H ε : ℝ), slopeRange d →
      H₀ ≤ H → w₀ ≤ width d → DustLayout (span n d) Q → 0 < ε →
      let w := width d
      let D := span n d
      (∫ σ, shortCycleMass ε σ ∂permLaw n arr d) ≤ C *
        (Q * (w * Real.log w + 1) / n + w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
          Real.exp H * (n * d ^ 2 / Q + 1 / Real.rpow w (1 / 4 : ℝ)) +
          Q * ε + H * Real.rpow w (-1 / 2 : ℝ) + (D + 1) * Real.exp (-c * Real.rpow w (1 / 4 : ℝ)))

end LuceCycles.Statements
