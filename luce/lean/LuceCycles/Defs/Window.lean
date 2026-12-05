-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Deadlines

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LuceCycles

/-- Section 10.3. The critical-window assumption with a positive finite parameter. -/
def InCriticalWindow (d : ℕ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ slopeSequence d ∧ Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (c ^ 2))

/-- Section 10.3. The separation scale of the top-down exposure. -/
noncomputable def windowR (K d : ℝ) : ℕ := ⌈K * width d * Real.log (width d)⌉₊

/-- Section 10.3. Active labels at a time between their first and second arrivals. -/
noncomputable def activeCount {n : ℕ} (tx : DeadlineSample n) (t : ℝ) : ℕ :=
  Set.ncard {i : Fin n | tx.1 i ≤ t ∧ t < secondTime tx i}

/-- Section 10.3. The rank given by the deterministic increasing order of log-time means. -/
def nominalRank {n : ℕ} (arr : Arrangement) (i : Fin n) : ℕ :=
  match arr with
  | .fastFirst => index i
  | .fastLast => n + 1 - index i

/-- Section 10.3. The high labels have the last `m` indices when `n=2m+ω`. -/
def highLabel {n : ℕ} (i : Fin (n / 2)) : Fin n :=
  ⟨n - n / 2 + i.val, by have := i.isLt; omega⟩

/-- Section 10.3. The first or folded coordinate, with the odd middle vertex omitted. -/
def windowCoordinate {n : ℕ} (arr : Arrangement) (i : Fin n) : Option ℕ :=
  match arr with
  | .fastFirst => some (index i)
  | .fastLast =>
    if index i ≤ n / 2 then some (n + 1 - index i)
    else if n - n / 2 < index i then some (index i) else none

/-- Section 10.3. The rows on the primary side in the coordinate description. -/
def IsPrimaryRow {n : ℕ} (arr : Arrangement) (i : Fin n) : Prop :=
  arr = .fastFirst ∨ index i ≤ n / 2

/-- Section 10.3, display (window-centring). A clock's rank-time centring interval. -/
def CentredAt {n : ℕ} (A d : ℝ) (t : Clocks n) (j : Fin n) : Prop :=
  orderedTime t j ∈ Set.Icc (Real.exp (d * j.val - A)) (Real.exp (d * j.val + A))

/-- Section 10.3. The bulk range of the rank-time estimate for `B₁`. -/
def CentringRange {n : ℕ} (B d : ℝ) (j : Fin n) : Prop :=
  B * width d ≤ (index j : ℝ) ∧ (index j : ℝ) ≤ n - B * width d

/-- Section 10.3(4). Early deadline deviations of primary rows. -/
noncomputable def earlyDeadlineDeviation {n : ℕ} (arr : Arrangement) (d : ℝ)
    (j : Fin n) (tx : DeadlineSample n) : Prop :=
  let w := width d
  let M₁ : ℕ := ⌈(2 / 3 : ℝ) * w * Real.log w⌉₊
  ∃ i : Fin n, IsPrimaryRow arr i ∧ index j < nominalRank arr i ∧
    (deadlinesFrom (deadlineObservation tx) i : ℤ) < (index j : ℤ) - M₁

/-- Section 10.3(4). Upper bound on high-row deadlines in the fast-last window. -/
def HighDeadlinesBounded {n : ℕ} (K d : ℝ) (tx : DeadlineSample n) : Prop :=
  let w := width d
  let R := windowR K d
  let M₂ : ℕ := ⌈3 * w * Real.log (Real.log w)⌉₊
  ∀ j : Fin n, (n : ℝ) / 2 + R ≤ (index j : ℝ) → index j ≤ n - R →
    ∀ i : Fin n, index j < index i →
      deadlinesFrom (deadlineObservation tx) i ≤ n - index j + M₂

/-- Lemma 10.4(2). The deterministic deadline count at the slot with predecessor p. -/
def DeadlineCountIdentity {n : ℕ} (tx : DeadlineSample n) (j : Fin n) : Prop :=
  (Set.ncard {i : Fin n | deadlinesFrom (deadlineObservation tx) i ≤ j.val} : ℤ)
    = (index j : ℤ) - activeCount tx (orderedTime tx.1 j)

/-- Lemma 10.4(2). All first and second arrival times are pairwise distinct. -/
def NoDeadlineTies {n : ℕ} (tx : DeadlineSample n) : Prop :=
  Function.Injective (Sum.elim tx.1 (secondTime tx) : Fin n ⊕ Fin n → ℝ)

/-- Lemma 10.4(2). No ties almost surely, and the count on the no-ties event
of the positive-wait clock model of Section 10.1. -/
def NoTiesDeadlineClause {n : ℕ} (μ : Measure (DeadlineSample n)) : Prop :=
  (∀ᵐ tx ∂μ, NoDeadlineTies tx) ∧
  ∀ (tx : DeadlineSample n) (j : Fin n), (∀ i, 0 < tx.2 i) → NoDeadlineTies tx →
    DeadlineCountIdentity tx j

/-- Section 10.3. The common clock estimates with the deterministic deadline
clause supplied by the chosen formulation. -/
def WindowClockEstimatesWith (deadlineClause : ∀ {n : ℕ}, Measure (DeadlineSample n) → Prop)
    (A₂ B₁ K C c' : ℝ) : Prop :=
  (∀ (n : ℕ) (d : ℝ) (arr : Arrangement), 2 ≤ n → slopeRange d →
    let w := width d
    let μ := deadlineLaw n arr d
    (∀ j : Fin n, CentringRange B₁ d j →
      1 - C * Real.exp (-c' * w) ≤ chance μ {tx | CentredAt A₂ d tx.1 j}) ∧
    (arr = .fastLast → ∀ j : Fin (n / 2), CentringRange B₁ d j →
      1 - C * Real.exp (-c' * w) ≤ chance μ {tx | CentredAt A₂ d (tx.1 ∘ highLabel) j}) ∧
    deadlineClause μ ∧
    (∀ j : Fin n, B₁ * w ≤ (index j : ℝ) - (⌈(2 / 3 : ℝ) * w * Real.log w⌉₊ : ℕ) →
      chance μ (earlyDeadlineDeviation arr d j) ≤
        C * Real.rpow w (-(1 / 3 : ℝ)) + C * Real.exp (-c' * w))) ∧
  (∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
    let μ := fun k => deadlineLaw (k + 1) arr (d (k + 1))
    WithHighProbability μ (fun k =>
      let dₙ := d (k + 1)
      let w := width dₙ
      let R : ℝ := windowR K dₙ
      {tx |
        (∀ j : Fin (k + 1), CentringRange B₁ dₙ j → CentredAt A₂ dₙ tx.1 j) ∧
        (arr = .fastLast → ∀ j : Fin ((k + 1) / 2), CentringRange B₁ dₙ j →
          CentredAt A₂ dₙ (tx.1 ∘ highLabel) j) ∧
        (∀ j : Fin (k + 1), R / 4 ≤ (index j : ℝ) → (index j : ℝ) ≤ (k + 1) - R / 4 →
          (19 / 20 : ℝ) * w ≤ (activeCount tx (orderedTime tx.1 j) : ℝ) ∧
          (activeCount tx (orderedTime tx.1 j) : ℝ) ≤ (21 / 20 : ℝ) * w) ∧
        (∀ i : Fin (k + 1),
          |(index (rankMap tx.1 i) : ℝ) - nominalRank arr i| ≤ R / 20 ∧
          |(deadlinesFrom (deadlineObservation tx) i : ℝ) - nominalRank arr i| ≤ R / 20) ∧
        (arr = .fastLast → HighDeadlinesBounded K dₙ tx)}))

/-- Sections 10.4–10.5. The original shared predicate used to choose the
constants for the supply and two-path estimates. -/
def WindowClockEstimates (A₂ B₁ K C c' : ℝ) : Prop :=
  WindowClockEstimatesWith (fun {n} _ =>
    ∀ (tx : DeadlineSample n) (j : Fin n), Function.Injective tx.1 →
      (∀ i, 0 < tx.2 i) → DeadlineCountIdentity tx j) A₂ B₁ K C c'

/-- Section 10.4. Allotment codes for the primary, secondary and middle ranks. -/
def windowPart {n : ℕ} (arr : Arrangement) (j : Fin n) : ℕ :=
  match arr with
  | .fastFirst => 0
  | .fastLast =>
    if index j ≤ n / 2 then 1 else if index j ≤ n - n / 2 then 2 else 0

/-- Section 10.4. The graph at cut `j`, before the primary rank query. -/
noncomputable def graphAtCut {n : ℕ} (arr : Arrangement) (j : ℕ)
    (tx : DeadlineSample n) : PartialGraph n :=
  let b := deadlinesFrom (deadlineObservation tx)
  revealEdges (rankMap tx.1) fun i r =>
    (windowPart arr r = 0 ∧ j < index r) ∨
    (arr = .fastLast ∧ windowPart arr r = 1 ∧ b i ≤ n - j)

/-- Section 10.4. The graph at a secondary query, after the primary query and preceding rows
in that batch, with the fixed tie order given by the labels. -/
noncomputable def graphAtSecondary {n : ℕ} (j : Fin n) (i : Fin n)
    (tx : DeadlineSample n) : PartialGraph n :=
  let b := deadlinesFrom (deadlineObservation tx)
  let σ := rankMap tx.1
  extendGraph (graphAtCut .fastLast (index j) tx) σ fun i' r =>
    (r = j) ∨ (windowPart .fastLast r = 1 ∧ b i' = n + 1 - index j ∧ i' < i)

/-- Section 10.4. The range of cuts in the supply-of-singletons estimate. -/
def SupplyRange (arr : Arrangement) (n R : ℕ) (j : ℤ) : Prop :=
  (if arr = .fastFirst then (R : ℤ) else (n : ℤ) - (n / 2 : ℕ) + R) ≤ j ∧
    j ≤ (n : ℤ) - R

/-- Section 10.4. A singleton has no revealed incoming or outgoing edge. -/
def IsSingleton {n : ℕ} (G : PartialGraph n) (v : Fin n) : Prop :=
  FreeLabel G v ∧ FreeSlot G v

/-- Section 10.4. The numerical interval for each candidate count. -/
def CandidateCount (w : ℝ) (N : ℕ) : Prop :=
  (19 / 20 : ℝ) * w ≤ (N : ℝ) ∧ (N : ℝ) ≤ (21 / 20 : ℝ) * w

/-- Section 10.4. Primary and secondary candidate and singleton bounds for one sample.
The sets counted use only the observations available at each query. -/
def SingletonSupply {n : ℕ} (arr : Arrangement) (K d p₀ : ℝ)
    (tx : DeadlineSample n) : Prop :=
  let R := windowR K d
  let w := width d
  let b := deadlinesFrom (deadlineObservation tx)
  let part := windowPart (n := n) arr
  let allotted := allottedPart part (rankMap tx.1)
  ∀ j : Fin n, SupplyRange arr n R (index j) →
    let G := graphAtCut arr (index j) tx
    let primary := eligibleRows b allotted G 0 (index j)
    CandidateCount w primary.ncard ∧
    p₀ * w ≤ (Set.ncard {i ∈ primary | IsSingleton G i ∧
      if arr = .fastFirst then (index i : ℝ) ≤ (index j : ℝ) - w else index i ≤ n / 2} : ℝ) ∧
    (arr = .fastLast →
      let p := n + 1 - index j
      ∀ i : Fin n, allotted i = 1 → b i = p →
        let H := graphAtSecondary j i tx
        let candidates := eligibleRanks part H 1 p
        CandidateCount w candidates.ncard ∧
        p₀ * w ≤ (Set.ncard {r ∈ candidates | index r ≤ n / 2 ∧ IsSingleton H r ∧
          r ∈ eligibleRows b allotted H 0 (index j - 1)} : ℝ))

/-- Section 10.4. Uniform, high-probability supply at all the prescribed queries. -/
def SupplyEstimate (K p₀ : ℝ) : Prop :=
  ∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
    WithHighProbability (fun k => deadlineLaw (k + 1) arr (d (k + 1)))
      (fun k => {tx | SingletonSupply arr K (d (k + 1)) p₀ tx})

end LuceCycles
