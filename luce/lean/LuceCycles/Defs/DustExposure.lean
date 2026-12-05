-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Dust
import LuceCycles.Defs.Bins

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Lemma 10.8. Each cycle appears once as a vertex set; its weight is the sum of
its vertices' weights. Fixed points each contribute their own singleton cycle. -/
noncomputable def shortCycleWeight {k : ℕ} (a : Fin k → ℝ) (t : ℝ)
    (σ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ cycle ∈ Finset.univ.image (markedCycle σ),
    let weight := ∑ i ∈ cycle, a i
    if weight ≤ t then weight else 0

/-- Lemma 10.9. The rows and slots of each part exhaust the free endpoints,
with equal cardinalities on each side. -/
def IsMatchingPartition {n r : ℕ} (G : PartialGraph n)
    (rows slots : Fin n → Option (Fin r)) : Prop :=
  (∀ i, (rows i).isSome = true ↔ FreeLabel G i) ∧
  (∀ j, (slots j).isSome = true ↔ FreeSlot G j) ∧
  ∀ p : Fin r, Set.ncard {i | rows i = some p} = Set.ncard {j | slots j = some p}

/-- Lemma 10.9. Full assignments for a product of freely matched parts. The
uniform measure on this Cartesian product makes all block bijections independent. -/
def matchingPartCompletions {n r : ℕ} (G : PartialGraph n)
    (rows slots : Fin n → Option (Fin r)) : Set (Equiv.Perm (Fin n)) :=
  {σ ∈ completions G | ∀ i, rows i = slots (σ i)}

/-- Lemma 10.9. Number of B-vertices in short cycles that use an unexposed edge. -/
noncomputable def newlyCompletedMass {n : ℕ} (G : PartialGraph n) (B : Finset (Fin n))
    (t : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ((B.filter fun i => (cycleLength σ i : ℝ) ≤ t ∧ ¬ ClosedComponent G i).card : ℝ)

/-- Lemma 10.10. Restrict the recorded slot order to the specified part
and leave its held slots and all other parts untouched. -/
noncomputable def holdbackPartHistory {n : ℕ} (G : PartialGraph n)
    (slots held : Finset (Fin n)) (step : ℕ)
    (sample : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : PartialGraph n := by
  classical
  let order := (List.ofFn fun j : Fin n => sample.2 j).filter
    (fun j => decide (j ∈ slots ∧ j ∉ held))
  exact extendGraph G sample.1 (fun _ j => j ∈ order.take step)

/-- Section 10, Local regions. For the fast-first arrangement choose any piece,
and for the fast-last arrangement choose the lower index of a reflected pair. -/
def ValidDustRegion (arr : Arrangement) (Q q : ℕ) : Prop :=
  q < (if arr = .fastFirst then Q else Q / 2)

/-- Equation (nodust-L). The admissible even number of pieces and their minimum log-length. -/
def DustLayout (D : ℝ) (Q : ℕ) : Prop :=
  2 ≤ Q ∧ Even Q ∧ 20 ≤ D / Q

/-- Section 10, Local regions. The shell bins of a piece, at depth h from each end. -/
def dustShell (L : ℝ) (q h : ℕ) : List TimeBin :=
  let A := q * L
  let B := (q + 1 : ℕ) * L
  [.log (A + h) (A + h + 1), .log (B - h - 1) (B - h)]

/-- Section 10, Local regions. The central bin left after the unit shells. -/
noncomputable def dustCore (L : ℝ) (q : ℕ) : TimeBin :=
  .log (q * L + centralStart L) ((q + 1 : ℕ) * L - centralStart L)

/-- Section 10, Local regions. The region's one or two pieces in a fixed order. -/
def dustRegionPieces (arr : Arrangement) (Q q : ℕ) : List ℕ :=
  if arr = .fastFirst then [q] else [q, Q - 1 - q]

/-- Section 10, Local regions. Shells in increasing depth, followed by the cores. -/
noncomputable def dustBins (arr : Arrangement) (D : ℝ) (Q q : ℕ) : List TimeBin :=
  let L := D / Q
  let pieces := dustRegionPieces arr Q q
  ((List.range (centralStart L)).flatMap fun h => pieces.flatMap fun p => dustShell L p h) ++
    pieces.map (dustCore L)

/-- Section 10, Local regions. Ordered clocks, bin tags and initially revealed
edges. The final tag denotes the complement of the region. -/
noncomputable def dustInitial {n : ℕ} (arr : Arrangement) (d H : ℝ) (Q q : ℕ)
    (t : Clocks n) : Clocks n × (Fin n → ℕ) × PartialGraph n :=
  let D := span n d
  let bins := dustBins arr D Q q
  let tags := memberships (timeBinTag D (width d) bins) t
  let G := revealEdges (rankMap t) fun i _ =>
    tags i = bins.length ∨ ∃ I ∈ bins, ExceptionalIn arr d H I t i
  (orderedTimes t, tags, G)

/-- Lemma 10.11. The number of unit-bin queries, before any core is processed. -/
noncomputable def dustUnitCount (arr : Arrangement) (D : ℝ) (Q : ℕ) : ℕ :=
  (if arr = .fastFirst then 2 else 4) * centralStart (D / Q)

/-- Lemma 10.11. Count external free slots immediately before this unit bin. -/
noncomputable def dustExternalCount {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (Q q b : ℕ) (t : Clocks n) : ℕ := by
  classical
  let (times, tags, initial) := dustInitial arr d H Q q t
  let bins := dustBins arr (span n d) Q q
  let G := extendGraph initial (rankMap t) (fun i _ => tags i < b)
  let rows := Finset.univ.filter fun i => tags i = b ∧ FreeLabel G i
  let slots := Finset.univ.filter fun j =>
    timeBinTag (span n d) (width d) bins (times j) = b ∧ FreeSlot G j
  exact (externalSlots G rows slots).card

/-- Section 10, Local regions. The good labels whose nominal log-time is at
least 8 log w from either end of their piece. -/
def GoodDustLabel {n : ℕ} (arr : Arrangement) (d : ℝ) (Q q : ℕ) (i : Fin n) : Prop :=
  let L := span n d / Q
  let η := eta arr d i
  ∃ p ∈ dustRegionPieces arr Q q,
    p * L + 8 * Real.log (width d) ≤ η ∧ η ≤ (p + 1 : ℕ) * L - 8 * Real.log (width d)

/-- Lemma 10.12. A free slot of a core with left endpoint u is held if its
clock lies in the prescribed short interval. -/
noncomputable def DustHeldSlot (w : ℝ) (I : TimeBin) (t : ℝ) : Prop :=
  match I with
  | .log u _ => t ∈ Set.Icc (Real.exp u * Real.exp 2)
      (Real.exp u * Real.exp 2 + Real.exp u * Real.rpow w (-3 / 4 : ℝ))
  | _ => False

/-- Lemma 10.12. Complete all shell bins and expose each core apart from its
held slots. A random order within the core reveals exactly these same edges. -/
noncomputable def dustResidualGraph {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (Q q : ℕ) (t : Clocks n) : PartialGraph n :=
  let (times, tags, G) := dustInitial arr d H Q q t
  let bins := dustBins arr (span n d) Q q
  extendGraph G (rankMap t) fun i j =>
    match bins[tags i]? with
    | none => False
    | some I => tags i < dustUnitCount arr (span n d) Q ∨
        ¬ DustHeldSlot (width d) I (times j)

/-- Lemma 10.12. The residual observation includes the initial data and the
revealed edges. The independent order inside a core has no effect on this graph. -/
noncomputable def dustResidualObservation {n : ℕ} (arr : Arrangement) (d H : ℝ) (Q q : ℕ)
    (t : Clocks n) :=
  (dustInitial arr d H Q q t, dustResidualGraph arr d H Q q t)

/-- Section 10, Local regions. There is one residual core in a fast-first
region and two in a fast-last region. -/
def dustCoreCount (arr : Arrangement) : ℕ :=
  if arr = .fastFirst then 1 else 2

/-- Lemma 10.12. The free endpoints partition by core, in the same order as
the initial bin tags. The outside tag follows every core. -/
noncomputable def dustResidualParts {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (Q q : ℕ) (t : Clocks n) :
    (Fin n → Option (Fin (dustCoreCount arr))) ×
      (Fin n → Option (Fin (dustCoreCount arr))) := by
  classical
  let (times, tags, _) := dustInitial arr d H Q q t
  let D := span n d
  let bins := dustBins arr D Q q
  let G := dustResidualGraph arr d H Q q t
  let units := dustUnitCount arr D Q
  let core := fun tag : ℕ =>
    if h : units ≤ tag ∧ tag - units < dustCoreCount arr then
      some (⟨tag - units, h.2⟩ : Fin (dustCoreCount arr))
    else none
  exact (fun i => if FreeLabel G i then core (tags i) else none,
    fun j => if FreeSlot G j then core (timeBinTag D (width d) bins (times j)) else none)

/-- Lemma 10.12. Product of the uniform bijections of the residual cores,
lifted to full permutations using the already revealed edges. -/
noncomputable def dustResidualUniform {n : ℕ} (arr : Arrangement) (d H : ℝ)
    (Q q : ℕ) (t : Clocks n) : Measure (Equiv.Perm (Fin n)) :=
  let (rows, slots) := dustResidualParts arr d H Q q t
  uniformOn (matchingPartCompletions (dustResidualGraph arr d H Q q t) rows slots)

/-- Lemmas 10.12 and 10.13. The exceptional-label term uses this absolute exponent. -/
noncomputable def dustExceptionRate : ℝ := 1 / (Real.exp 8 - 1)

/-- Equation (nodust-closed). Per-good-label pre-completion closure bound and
budget for the failure of the initial-data event. -/
noncomputable def dustClosureBound (C c D w H : ℝ) (Q : ℕ) : ℝ :=
  2 * w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
    C * Real.exp H * (D / (Q * w) + Real.log w / Real.rpow w (1 / 4 : ℝ)) +
    C * (D / Q + 1) * Real.exp (-c * Real.rpow w (1 / 4 : ℝ))

/-- Equation (nodust-closed). The closure budget for the residual exposure
when the non-held slots are exposed in any order. -/
noncomputable def dustResidualClosureBound (C c D w H : ℝ) (Q : ℕ) : ℝ :=
  2 * w ^ (-8 : ℤ) + Real.exp (-dustExceptionRate * H) +
    C * Real.exp H * (D / (Q * w) + 1 / Real.rpow w (1 / 4 : ℝ)) +
    C * (D / Q + 1) * Real.exp (-c * Real.rpow w (1 / 4 : ℝ))

end LuceCycles
