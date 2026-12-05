-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Assignments

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Section 5.1. The types of deterministic clock-time bins. -/
inductive TimeBin
  | early
  | log (left right : ℝ)
  | late (x : ℕ)
  | suffix

/-- Section 5.1. The beginning of the extreme suffix in the units used for late bins. -/
noncomputable def suffixIndex (w : ℝ) : ℕ := ⌊Real.log w / 2⌋₊

/-- Section 5.1. The bins to which the estimates apply. -/
def ValidBin (D w : ℝ) (I : TimeBin) : Prop :=
  match I with
  | .early => True
  | .log h h' => 0 ≤ h ∧ h' ≤ D ∧ (h' - h = 1 ∨ h' - h ∈ Set.Icc 6 8)
  | .late x => 1 ≤ x ∧ x < suffixIndex w
  | .suffix => True

/-- Section 5.1. Clock values in a bin, using half-open intervals at common boundaries. -/
noncomputable def binTimes (D w : ℝ) (I : TimeBin) : Set ℝ :=
  match I with
  | .early => Set.Ico 0 1
  | .log h h' => Set.Ico (Real.exp h) (Real.exp h')
  | .late x => Set.Ico (x * Real.exp D) ((x + 1 : ℝ) * Real.exp D)
  | .suffix => Set.Ici (suffixIndex w * Real.exp D)

/-- Section 5.1. The width of a nonsuffix bin in clock time. -/
noncomputable def binWidth (D : ℝ) (I : TimeBin) : ℝ :=
  match I with
  | .early => 1
  | .log h h' => Real.exp h' - Real.exp h
  | .late _ => Real.exp D
  | .suffix => 0

/-- Section 5.1. The expected number of clocks in the bin. -/
noncomputable def binMean (n : ℕ) (arr : Arrangement) (d : ℝ) (I : TimeBin) : ℝ :=
  ∑ i : Fin n, chance (expMeasure (rate arr d i)) (binTimes (span n d) (width d) I)

/-- Section 5.1. The tested condition for an exceptional label within a nonsuffix bin. -/
def ExceptionalIn {n : ℕ} (arr : Arrangement) (d H : ℝ) (I : TimeBin)
    (t : Clocks n) (i : Fin n) : Prop :=
  I ≠ .suffix ∧ t i ∈ binTimes (span n d) (width d) I ∧
    H < rate arr d i * binWidth (span n d) I

/-- Lemma 5.1. The revised exceptional-label convention includes every label in the suffix. -/
def RevisedExceptionalIn {n : ℕ} (arr : Arrangement) (d H : ℝ) (I : TimeBin)
    (t : Clocks n) (i : Fin n) : Prop :=
  (I = .suffix ∧ t i ∈ binTimes (span n d) (width d) .suffix) ∨ ExceptionalIn arr d H I t i

/-- Section 5.1. The deterministic rank localization required by the bin estimate. -/
def BinRankRange {n : ℕ} (d A : ℝ) (I : TimeBin) (j : Fin n) : Prop :=
  match I with
  | .early => d * j.val ≤ A
  | .log h _ => |d * j.val - h| ≤ A
  | .late _ => span n d - A ≤ d * j.val
  | .suffix => True

/-- Section 5.2. The integer distance from the endpoints to the central bin. -/
noncomputable def centralStart (D : ℝ) : ℕ := ⌊(D - 6) / 2⌋₊

/-- Section 5.2. The order of the bins following the initial exceptional and suffix reveals. -/
noncomputable def binOrder (D w : ℝ) (leftFirst : ℕ → Bool) : List TimeBin :=
  let X := suffixIndex w
  let b := centralStart D
  let late := ((List.range (X - 1)).map (fun x => TimeBin.late (x + 1))).reverse
  let paired := (List.range b).flatMap fun (h : ℕ) =>
    let L := TimeBin.log (h : ℝ) ((h : ℝ) + 1)
    let R := TimeBin.log (D - (h : ℝ) - 1) (D - (h : ℝ))
    if leftFirst h then [L, R] else [R, L]
  late ++ [.early] ++ paired ++ [.log b (D - b)]

/-- Section 5.2. Deterministic bin tags for each clock. The suffix follows the listed bins. -/
noncomputable def timeBinTag (D w : ℝ) (bins : List TimeBin) (t : ℝ) : ℕ := by
  classical
  exact bins.findIdx (fun I => decide (t ∈ binTimes D w I))

/-- Section 5.2. The bin memberships, ordered times and exceptional reveals on which Γ depends. -/
noncomputable def exceptionalBinObservation {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (leftFirst : ℕ → Bool) (t : Clocks n) : Clocks n × (Fin n → ℕ) × PartialGraph n :=
  let bins := binOrder (span n d) (width d) leftFirst
  let tags := memberships (timeBinTag (span n d) (width d) bins) t
  (orderedTimes t, tags, revealEdges (rankMap t) (fun i _ =>
    ∃ I ∈ bins, ExceptionalIn arr d H I t i))

/-- Section 5.2. Initial observations also reveal all suffix assignments. -/
noncomputable def initialBinObservation {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (leftFirst : ℕ → Bool) (t : Clocks n) : Clocks n × (Fin n → ℕ) × PartialGraph n :=
  let bins := binOrder (span n d) (width d) leftFirst
  let (times, tags, exceptions) := exceptionalBinObservation arr d H leftFirst t
  (times, tags, extendGraph exceptions (rankMap t) (fun i _ => tags i = bins.length))

/-- Section 5.2. The revealed graph just before the indicated bin is processed. -/
noncomputable def graphBeforeBin {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (leftFirst : ℕ → Bool) (t : Clocks n) (b : ℕ) : PartialGraph n :=
  let (_, tags, initial) := initialBinObservation arr d H leftFirst t
  extendGraph initial (rankMap t) (fun i _ => tags i < b)

/-- Section 5.2. The external-slot count before a particular bin is exposed. -/
noncomputable def externalCountInBin {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (leftFirst : ℕ → Bool) (t : Clocks n) (b : ℕ) : ℕ := by
  classical
  let D := span n d
  let w := width d
  let tags := timeBinTag D w (binOrder D w leftFirst)
  let G := graphBeforeBin arr d H leftFirst t b
  let rows := Finset.univ.filter fun i => tags (t i) = b ∧ FreeLabel G i
  let slots := Finset.univ.filter fun j => tags (orderedTime t j) = b ∧ FreeSlot G j
  exact (externalSlots G rows slots).card

/-- Section 5.3. A single adaptive exposure query of a row or slot, or a stop. -/
inductive ExposureQuery (n : ℕ)
  | row (i : Fin n)
  | slot (j : Fin n)
  | stop

/-- Section 5.3. Data visible when choosing the next query. -/
abbrev ExposureView (n : ℕ) :=
  Clocks n × (Fin n → ℕ) × Equiv.Perm (Fin n) × PartialGraph n

/-- Section 5.3. Independent random order, available for the holdback phase. -/
noncomputable def exposureLaw (n : ℕ) (arr : Arrangement) (d : ℝ) :
    Measure (Clocks n × Equiv.Perm (Fin n)) :=
  (clocksLaw n arr d).prod (uniformFinite (Equiv.Perm (Fin n)))

/-- Section 5.3. The measure of the clock vector and independent random order. -/
instance {n : ℕ} {arr : Arrangement} {d : ℝ} :
    IsProbabilityMeasure (exposureLaw n arr d) := by
  unfold exposureLaw uniformFinite
  infer_instance

/-- Section 5.3. Run a finite adaptive plan from ordered times, memberships,
the independent random order and the observed assignments. -/
noncomputable def runExposure {n : ℕ} (bin : ℝ → ℕ)
    (plan : ℕ → ExposureView n → ExposureQuery n)
    (sample : Clocks n × Equiv.Perm (Fin n)) : ExposureView n :=
  let (t, seed) := sample
  let initialData := (orderedTimes t, memberships bin t, seed)
  let σ := rankMap t
  let G := (List.range n).foldl (fun G k => match plan k
    (initialData.1, initialData.2.1, initialData.2.2, G) with
      | .row i => extendGraph G σ (fun i' _ => i' = i)
      | .slot j => extendGraph G σ (fun _ j' => j' = j)
      | .stop => G) ⟨fun _ => none⟩
  (initialData.1, initialData.2.1, initialData.2.2, G)

end LuceCycles
