-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Assignments

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles

/-- Section 10.1. The clock vector paired with its independent second waiting times. -/
abbrev DeadlineSample (n : ℕ) := Clocks n × Clocks n

/-- Section 10.1. Two independent clock vectors with the same rates. -/
noncomputable def deadlineLaw (n : ℕ) (arr : Arrangement) (d : ℝ) :
    Measure (DeadlineSample n) :=
  (clocksLaw n arr d).prod (clocksLaw n arr d)

/-- Section 10.1. The two independent clock vectors jointly have probability one. -/
instance {n : ℕ} {arr : Arrangement} {d : ℝ} : IsProbabilityMeasure (deadlineLaw n arr d) := by
  unfold deadlineLaw
  infer_instance

/-- Section 10.1. Second arrival time of the given label. -/
def secondTime {n : ℕ} (tx : DeadlineSample n) (i : Fin n) : ℝ := tx.1 i + tx.2 i

/-- Section 10.1. All second times and the ordered first times. -/
noncomputable def deadlineObservation {n : ℕ} (tx : DeadlineSample n) : Clocks n × Clocks n :=
  (secondTime tx, orderedTimes tx.1)

/-- Section 10.1. Deadline computed from observed second times and ordered first times. -/
noncomputable def deadlinesFrom {n : ℕ} (obs : Clocks n × Clocks n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => obs.2 j < obs.1 i).card

/-- Section 10.1. Lawful completions must respect each row's deadline. -/
def respectsDeadlines {n : ℕ} (b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, index (σ i) ≤ b i

/-- Section 10.1(b). Allotment of rows to the observed rank parts. -/
def allottedPart {n : ℕ} (part : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  part ∘ σ

/-- Section 10.1(b). Admissible bijections for the given allotment and deadlines. -/
def deadlineCompletions {n : ℕ} (b : Fin n → ℕ) (part allotted : Fin n → ℕ)
    (G : PartialGraph n) : Set (Equiv.Perm (Fin n)) :=
  {π ∈ completions G | respectsDeadlines b π ∧ allottedPart part π = allotted}

/-- Section 10.1(b). Restriction of a completed assignment to a single part. -/
noncomputable def partMatching {n : ℕ} (part : Fin n → ℕ) (p : ℕ)
    (σ : Equiv.Perm (Fin n)) : PartialGraph n :=
  revealEdges σ (fun _ j => part j = p)

/-- Section 10.1(c). Eligible free rows for the descending rank query. -/
def eligibleRows {n : ℕ} (b : Fin n → ℕ) (allotted : Fin n → ℕ)
    (G : PartialGraph n) (p j : ℕ) : Set (Fin n) :=
  {i | allotted i = p ∧ FreeLabel G i ∧ j ≤ b i}

/-- Section 10.1(d). Eligible ranks for the increasing deadline query. -/
def eligibleRanks {n : ℕ} (part : Fin n → ℕ) (G : PartialGraph n)
    (p deadline : ℕ) : Set (Fin n) :=
  {j | part j = p ∧ FreeSlot G j ∧ index j ≤ deadline}

/-- Section 10.1(c). Earlier rank queries of the same part. -/
noncomputable def previousRanks {n : ℕ} (part : Fin n → ℕ) (j : Fin n)
    (σ : Equiv.Perm (Fin n)) : PartialGraph n :=
  revealEdges σ (fun _ j' => part j' = part j ∧ j < j')

/-- Section 10.1(d). Earlier row queries in deadline order with a fixed tie order. -/
noncomputable def previousRows {n : ℕ} (b allotted : Fin n → ℕ)
    (tieOrder : Equiv.Perm (Fin n)) (i : Fin n) (σ : Equiv.Perm (Fin n)) : PartialGraph n :=
  revealEdges σ (fun i' _ => allotted i' = allotted i ∧
    (b i' < b i ∨ (b i' = b i ∧ tieOrder i' < tieOrder i)))

/-- Sections 10.1 and 10.2. The graph before any assignments have been revealed. -/
def emptyGraph (n : ℕ) : PartialGraph n := ⟨fun _ => none⟩

end LuceCycles
