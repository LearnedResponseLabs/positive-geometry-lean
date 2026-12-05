-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.WindowPaths
import LuceCycles.Defs.Displacement
import Mathlib.Probability.Distributions.Uniform

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LuceCycles

/-- Section 10, two-point function. The free head of the path containing the
mark, if the mark is in an open path. -/
noncomputable def openHead {n : ℕ} (G : PartialGraph n) (a : Fin n) : Option (Fin n) := by
  classical
  exact (List.finRange n).find? (fun h => decide (FreeLabel G h ∧ Reaches G a h))

/-- Section 10, two-point function. The free tail of the path containing the
mark, if the mark is in an open path. -/
noncomputable def openTail {n : ℕ} (G : PartialGraph n) (a : Fin n) : Option (Fin n) := by
  classical
  exact (List.finRange n).find? (fun t => decide (FreeSlot G t ∧ Reaches G t a))

/-- Section 10.1. Deadlines stored as counts in the finite range from 0 to n. -/
noncomputable def finiteDeadlines {n : ℕ} (tx : DeadlineSample n) : Fin n → Fin (n + 1) :=
  fun i => ⟨min n (deadlinesFrom (deadlineObservation tx) i), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Equation (closing-prob). Fast-first candidates are the eligible free rows
of the unique part. -/
noncomputable def firstCandidates {n : ℕ} (b : Fin n → Fin (n + 1))
    (G : PartialGraph n) (j : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => i ∈ eligibleRows (fun u => (b u).val) (fun _ => 0) G 0 j)

/-- Section 10, definition of Q. A prefix, with the rank of a forced closure
recorded on a dummy history and no further edges exposed there. -/
abbrev ClosureTrace (n : ℕ) := PartialGraph n × Option (Fin n)

/-- Section 10, definition of Q. The deadlines and the resulting trace. -/
abbrev ClosureSample (n : ℕ) := (Fin n → Fin (n + 1)) × ClosureTrace n

/-- Section 10, definition of Q. The finite trace space is discrete. -/
instance {n : ℕ} : MeasurableSpace (ClosureSample n) := ⊤

/-- Section 10, definition of Q. At the indicated ranks remove exactly the
candidate that would close the marked path; otherwise keep the ordinary query. -/
noncomputable def closureStep {n : ℕ} (b : Fin n → Fin (n + 1))
    (a low rank : Fin n) (trace : ClosureTrace n) : PMF (ClosureTrace n) := by
  classical
  rcases trace with ⟨G, stopped⟩
  exact if stopped.isSome then PMF.pure (G, stopped) else
    let candidates := firstCandidates b G (index rank)
    let allowed := if low < rank ∧ rank ≤ a ∧ openTail G a = some rank then
      candidates.filter (fun i => openHead G a ≠ some i)
      else candidates
    if h : allowed.Nonempty then
      (PMF.uniformOfFinset allowed h).map fun i =>
        (⟨fun v => if v = i then some rank else G.edge v⟩, none)
    else PMF.pure (G, some rank)

/-- Section 10, definition of Q. Descending query sequence. Below the protected
interval the ordinary rule resumes, as in the proof of Proposition 10.19. -/
noncomputable def closureTraceLaw {n : ℕ} (b : Fin n → Fin (n + 1)) (a low : Fin n) :
    PMF (ClosureTrace n) :=
  (List.finRange n).reverse.foldl
    (fun law j => law.bind (closureStep b a low j)) (PMF.pure (emptyGraph n, none))

/-- Section 10, definition of Q. Keep the original marginal of the deadlines.
Given the ordered first/second times the fast-first rule uses only these
deadlines, so averaging over their fibers gives the same law for the trace. -/
noncomputable def noClosureLaw {n : ℕ} (d : ℝ) (a low : Fin n) :
    Measure (ClosureSample n) :=
  Measure.sum fun b : Fin n → Fin (n + 1) =>
    (deadlineLaw n .fastFirst d) {tx | finiteDeadlines tx = b} •
      let traces : PMF (ClosureSample n) := (closureTraceLaw b a low).map (fun trace => (b, trace))
      traces.toMeasure

/-- Section 10, two-point function. The trace just before the rank-j query. -/
def closureGraph {n : ℕ} (sample : ClosureSample n) (j : ℕ) : PartialGraph n :=
  ⟨fun i => (sample.2.1.edge i).filter (fun r => decide (j < index r))⟩

/-- Section 10, two-point function. Sum of the spans of all free heads
or of just the eligible ones. Singletons contribute zero. -/
noncomputable def graphSpan {n : ℕ} (G : PartialGraph n) (heads : Finset (Fin n)) : ℝ :=
  ∑ h ∈ heads, match openTail G h with
    | none => 0
    | some t => (index h : ℝ) - index t

/-- Equation (span) and Lemma 10.17. V before query j in the trace, with a
zero value after absorption. -/
noncomputable def traceSpan {n : ℕ} (sample : ClosureSample n) (j : ℕ) : ℝ := by
  classical
  exact if (sample.2.2.map index).any (fun r => decide (j < r)) then 0 else
    let G := closureGraph sample j
    graphSpan G (Finset.univ.filter (FreeLabel G))

/-- Proposition 10.19. The open span belonging to paths with eligible heads. -/
noncomputable def eligibleSpan {n : ℕ} (sample : ClosureSample n) (j : Fin n) : ℝ :=
  let G := closureGraph sample (index j)
  graphSpan G (firstCandidates sample.1 G (index j))

/-- Proposition 10.19. Indicator that the mark's tail is the rank being queried. -/
noncomputable def tailQuery {n : ℕ} (sample : ClosureSample n) (a j : Fin n) : ℝ := by
  classical
  exact if openTail (closureGraph sample (index j)) a = some j ∧
      ¬ (sample.2.2.map index).any (fun r => decide (index j < r)) = true then 1 else 0

/-- Proposition 10.19. Indicator that the mark's head is a candidate. -/
noncomputable def headEligible {n : ℕ} (sample : ClosureSample n) (a j : Fin n) : ℝ := by
  classical
  let G := closureGraph sample (index j)
  exact if ∃ h ∈ firstCandidates sample.1 G (index j), openHead G a = some h then 1 else 0

/-- Equation (closing-prob). Original conditional closure probability evaluated
along Q; at the absorbing transition the likelihood factor vanishes. -/
noncomputable def closureHazard {n : ℕ} (sample : ClosureSample n) (a j : Fin n) : ℝ :=
  if a < j then 0 else if sample.2.2 = some j then 1 else
    tailQuery sample a j * headEligible sample a j /
      (firstCandidates sample.1 (closureGraph sample (index j)) (index j)).card

/-- Lemma 10.17. The set of queried ranks b+1,…,a. -/
def markedRanks {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => b < j ∧ j ≤ a

/-- Lemmas 10.17 and 10.18. H is the sum of the closure probabilities. -/
noncomputable def totalHazard {n : ℕ} (a b : Fin n) (sample : ClosureSample n) : ℝ :=
  ∑ j ∈ markedRanks a b, closureHazard sample a j

/-- Hypothesis 10.18. Sum of inverse spans before the indicated queries. -/
noncomputable def reciprocalSpan {n : ℕ} (a b : Fin n) (sample : ClosureSample n) : ℝ :=
  ∑ j ∈ markedRanks a b, (traceSpan sample (index j))⁻¹

/-- Proposition 10.19(a). Eligible-span flux along the marked path. -/
noncomputable def eligibleFlux {n : ℕ} (a b : Fin n) (sample : ClosureSample n) : ℝ :=
  ∑ j ∈ markedRanks a b,
    let A := (firstCandidates sample.1 (closureGraph sample (index j)) (index j)).card
    tailQuery sample a j * eligibleSpan sample j / (A * traceSpan sample (index j))

/-- Proposition 10.19(b). The eligibility residual along the marked path. -/
noncomputable def eligibilityResidual {n : ℕ} (a b : Fin n) (sample : ClosureSample n) : ℝ :=
  ∑ j ∈ markedRanks a b,
    let A := (firstCandidates sample.1 (closureGraph sample (index j)) (index j)).card
    tailQuery sample a j / A *
      (headEligible sample a j - eligibleSpan sample j / traceSpan sample (index j))

/-- Hypothesis 10.18 and Theorem 10.20. Q along the floored bulk marks. -/
noncomputable def bulkNoClosureLaws (d : ℕ → ℝ) (x y : ℝ) (k : ℕ) :
    Measure (ClosureSample (k + 1)) :=
  noClosureLaw (d (k + 1)) (floorLabel k x) (floorLabel k y)

/-- Hypothesis 10.18. Its convergence assertion for a single window sequence
and a single ordered pair of macroscopic coordinates. -/
def AveragingAt (d : ℕ → ℝ) (x y : ℝ) : Prop :=
  InProbability (bulkNoClosureLaws d x y)
    (fun k s =>
      let a := floorLabel k x
      let b := floorLabel k y
      totalHazard a b s - reciprocalSpan a b s) 0

/-- Theorem 10.20. The hazard-limit premise at a single ordered pair. -/
def HazardLimitAt (d : ℕ → ℝ) (κ x y : ℝ) : Prop :=
  InProbability (bulkNoClosureLaws d x y)
    (fun k => totalHazard (floorLabel k x) (floorLabel k y))
    (2 * (6 * κ ^ 2 / Real.pi ^ 2) * (x - y))

/-- Theorem 10.20. The integral defining the conditional second-moment profile. -/
noncomputable def twoPointProfile (τ : ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) * Real.exp (-2 * τ * u)

end LuceCycles
