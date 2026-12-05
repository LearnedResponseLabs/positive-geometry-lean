-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.WindowStops

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.TwoPaths

/-- The graph at a cut of the primary sweep, including the completed secondary batches. -/
noncomputable def cutGraph {n : ℕ} (arr : Arrangement) (j : ℕ) (b : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : PartialGraph n :=
  revealEdges σ fun i r =>
    (windowPart arr r = 0 ∧ j < index r) ∨
    (arr = .fastLast ∧ windowPart arr r = 1 ∧ b i ≤ n - j)

/-- The graph just before a secondary query, including earlier rows of its batch. -/
noncomputable def secondaryGraph {n : ℕ} (j i : Fin n) (b : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : PartialGraph n :=
  extendGraph (cutGraph .fastLast (index j) b σ) σ fun i' r =>
    r = j ∨ (windowPart .fastLast r = 1 ∧ b i' = n + 1 - index j ∧ i' < i)

theorem graphAtCut_eq_cutGraph {n : ℕ} (arr : Arrangement) (j : ℕ)
    (tx : DeadlineSample n) :
    graphAtCut arr j tx = cutGraph arr j (deadlinesFrom (deadlineObservation tx))
      (rankMap tx.1) := rfl

theorem graphAtSecondary_eq_secondaryGraph {n : ℕ} (j i : Fin n) (tx : DeadlineSample n) :
    graphAtSecondary j i tx = secondaryGraph j i (deadlinesFrom (deadlineObservation tx))
      (rankMap tx.1) := rfl

/-- Fixed data for the window in Lemma 10.6. -/
structure WindowData (n : ℕ) where
  arr : Arrangement
  b : Fin n → ℕ
  rows : Fin n → ℕ
  mark₁ : Fin n
  mark₂ : Fin n
  s₂ : ℕ
  R : ℕ
  N : ℕ
  w : ℝ
  p₀ : ℝ

def windowQueries {n : ℕ} (W : WindowData n) : List (WindowQuery n) :=
  shortWindowQueries W.arr W.b W.rows (W.s₂ + W.R) (W.N + 2 * W.R)

noncomputable def startGraph {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) :
    PartialGraph n :=
  cutGraph W.arr (W.s₂ + W.R) W.b σ

/-- The state after exactly the indicated prefix of answers has been exposed. -/
noncomputable def stateAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : PartialGraph n)
    (qs : List (WindowQuery n)) (t : ℕ) : PartialGraph n :=
  (qs.take t).foldl (revealWindowQuery σ) G

/-- All queries of ranks above the cut, including each such rank's secondary batch. -/
def cutDepth {n : ℕ} (qs : List (WindowQuery n)) (j : ℕ) : ℕ :=
  (qs.filter fun q => decide (j < index q.1)).length

/-- The range and separation hypotheses of Lemma 10.6. -/
def WindowRange {n : ℕ} (W : WindowData n) (s₁ : ℕ) : Prop :=
  windowCoordinate W.arr W.mark₁ = some s₁ ∧ windowCoordinate W.arr W.mark₂ = some W.s₂ ∧
  W.s₂ < s₁ ∧ W.s₂ + 3 * W.R < s₁ ∧ SupplyRange W.arr n W.R s₁ ∧
  ∀ j : ℤ, (W.s₂ : ℤ) - W.R - W.N ≤ j → j ≤ (W.s₂ : ℤ) + W.R →
    SupplyRange W.arr n W.R j

/-- The observable switch condition on the two free heads. -/
def SwitchReady {n : ℕ} (W : WindowData n) (G : PartialGraph n) : Prop :=
  ∃ h₁ h₂ : Fin n, Reaches G W.mark₁ h₁ ∧ FreeLabel G h₁ ∧
    Reaches G W.mark₂ h₂ ∧ FreeLabel G h₂ ∧ W.rows h₁ = W.rows h₂ ∧
    ∀ r, windowPart W.arr r = W.rows h₁ → FreeSlot G r →
      index r ≤ W.b h₁ ∧ index r ≤ W.b h₂

/-- The possible observations at the next query. -/
def candidates {n : ℕ} (W : WindowData n) (G : PartialGraph n)
    (q : WindowQuery n) : Set (Fin n) :=
  match q.2 with
  | none => eligibleRows W.b W.rows G 0 (index q.1)
  | some _ => eligibleRanks (windowPart W.arr) G 1 (n + 1 - index q.1)

/-- The singleton subsets in parts (a), (b1) and (b2) of Lemma 10.5. -/
def singletonAnswers {n : ℕ} (W : WindowData n) (G : PartialGraph n)
    (q : WindowQuery n) : Set (Fin n) :=
  {v ∈ candidates W G q | IsSingleton G v ∧
    match q.2 with
    | none =>
      if W.arr = .fastFirst then (index v : ℝ) ≤ (index q.1 : ℝ) - W.w
      else index v ≤ n / 2
    | some _ => index v ≤ n / 2 ∧ v ∈ eligibleRows W.b W.rows G 0 (index q.1 - 1)}

def MarkedHeadsAllotted {n : ℕ} (W : WindowData n) (G : PartialGraph n) : Prop :=
  W.arr = .fastLast → ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)),
    ∀ h, openHead G v = some h →
      (index h ≤ n / 2 ∧ W.rows h = 0) ∨ (n - n / 2 < index h ∧ W.rows h = 1)

def MarkedTestsPass {n : ℕ} (W : WindowData n) (G : PartialGraph n)
    (q : WindowQuery n) : Prop :=
  CandidateCount W.w (candidates W G q).ncard ∧
    W.p₀ * W.w ≤ ((singletonAnswers W G q).ncard : ℝ) ∧ MarkedHeadsAllotted W G

def InitialSingleton {n : ℕ} (W : WindowData n) (G : PartialGraph n) : Prop :=
  IsSingleton G W.mark₂

def SchedulePass {n : ℕ} (W : WindowData n) : Prop :=
  ShortSchedulePass W.arr W.w (W.N + 2 * W.R) (windowQueries W)

def BothIncoming {n : ℕ} (W : WindowData n) (G : PartialGraph n) : Prop :=
  ¬ FreeSlot G W.mark₁ ∧ ¬ FreeSlot G W.mark₂

def mergerTest {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) : Prop :=
  SameComponent (stateAt σ G qs (t + 1)) W.mark₁ W.mark₂

def closureTest {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) : Prop :=
  ClosedComponent (stateAt σ G qs (t + 1)) W.mark₁ ∨
    ClosedComponent (stateAt σ G qs (t + 1)) W.mark₂

def switchTest {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) : Prop :=
  SwitchReady W (stateAt σ G qs (t + 1))

def guardTest {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : Fin qs.length) : Prop :=
  MarkedTestsPass W (stateAt σ G qs t.val) (qs.get t)

def incomingTest {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) : Prop :=
  BothIncoming W (stateAt σ G qs (cutDepth qs (W.s₂ - W.R)))

theorem mergerTest_iff {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : Fin qs.length) :
    mergerTest W σ G qs t.val ↔ SameComponent (stateAt σ G qs (t.val + 1)) W.mark₁ W.mark₂ :=
  Iff.rfl

theorem closureTest_iff {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : Fin qs.length) :
    closureTest W σ G qs t.val ↔ ClosedComponent (stateAt σ G qs (t.val + 1)) W.mark₁ ∨
      ClosedComponent (stateAt σ G qs (t.val + 1)) W.mark₂ :=
  Iff.rfl

theorem switchTest_iff {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : Fin qs.length) :
    switchTest W σ G qs t.val ↔ SwitchReady W (stateAt σ G qs (t.val + 1)) :=
  Iff.rfl

theorem guardTest_iff {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : Fin qs.length) :
    guardTest W σ G qs t ↔ MarkedTestsPass W (stateAt σ G qs t.val) (qs.get t) :=
  Iff.rfl

theorem incomingTest_iff {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) :
    incomingTest W σ G qs ↔
      BothIncoming W (stateAt σ G qs (cutDepth qs (W.s₂ - W.R))) :=
  Iff.rfl

/-- The outcomes of the first-stop tests, including the two outcomes at the start. -/
inductive StopKind where
  | badSingleton | initiallyClosed | failure | merger | closure | switch | endOfWindow
  deriving DecidableEq, Repr

/-- Query numbers start at zero. Cumulative answer counts index cut tests. -/
inductive StopPosition where
  | initial
  | beforeQuery (t : ℕ)
  | afterQuery (t : ℕ)
  | atCut (t : ℕ)
  deriving DecidableEq, Repr

def StopPosition.depth : StopPosition → ℕ
  | .initial => 0
  | .beforeQuery t => t
  | .afterQuery t => t + 1
  | .atCut t => t

/-- The initial singleton, closed first mark, schedule, and switch tests. -/
noncomputable def initialStop {n : ℕ} (W : WindowData n) (G : PartialGraph n) :
    Option StopKind := by
  classical
  exact if ¬ InitialSingleton W G then some .badSingleton
    else if ClosedComponent G W.mark₁ then some .initiallyClosed
    else if ¬ SchedulePass W then some .failure
    else if SwitchReady W G then some .switch else none

/-- Tests (i), (ii), and (iii), in priority order, on the answer just revealed. -/
noncomputable def stopAfter {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) : Option StopKind := by
  classical
  exact if mergerTest W σ G qs t then some .merger
    else if closureTest W σ G qs t then some .closure
    else if switchTest W σ G qs t then some .switch else none

/-- Test (iv) at the checkpoint and before the next query. At the final cut
there is no next query, but the head allotments are still observable. -/
noncomputable def stopBefore {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) :
    Option (StopPosition × StopKind) := by
  classical
  exact if t = cutDepth qs (W.s₂ - W.R) ∧ ¬ incomingTest W σ G qs then
      some (.atCut t, .failure)
    else if h : t < qs.length then
      if guardTest W σ G qs ⟨t, h⟩ then none else some (.beforeQuery t, .failure)
    else if MarkedHeadsAllotted W (stateAt σ G qs t) then none
    else some (.atCut t, .failure)

/-- Results at one exposed prefix. At positive depth the answer is tested
before the cut test and before any test for the next query. -/
noncomputable def stopAtDepth {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) :
    Option (StopPosition × StopKind) :=
  (match t with
   | 0 => (initialStop W G).map fun k => (StopPosition.initial, k)
   | u + 1 => (stopAfter W σ G qs u).map fun k => (StopPosition.afterQuery u, k)).orElse
    (fun _ => stopBefore W σ G qs t)

/-- Search the tested prefixes in order, including the final prefix, before recording (v). -/
noncomputable def firstStop {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) :
    StopPosition × StopKind :=
  let qs := windowQueries W
  let G := startGraph W σ
  ((List.range (qs.length + 1)).findSome? (stopAtDepth W σ G qs)).getD
    (.atCut qs.length, .endOfWindow)

theorem firstStop_eq {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) :
    firstStop W σ =
      ((List.range ((windowQueries W).length + 1)).findSome?
        (fun t =>
          (match t with
           | 0 => (initialStop W (startGraph W σ)).map fun k => (StopPosition.initial, k)
           | u + 1 => (stopAfter W σ (startGraph W σ) (windowQueries W) u).map
               fun k => (StopPosition.afterQuery u, k)).orElse
            (fun _ => stopBefore W σ (startGraph W σ) (windowQueries W) t))).getD
        (.atCut (windowQueries W).length, .endOfWindow) := rfl

theorem stopAfter_eq {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (G : PartialGraph n) (qs : List (WindowQuery n)) (t : ℕ) :
    letI : Decidable (mergerTest W σ G qs t) := Classical.propDecidable _
    letI : Decidable (closureTest W σ G qs t) := Classical.propDecidable _
    letI : Decidable (switchTest W σ G qs t) := Classical.propDecidable _
    stopAfter W σ G qs t =
      if mergerTest W σ G qs t then some .merger else
      if closureTest W σ G qs t then some .closure else
      if switchTest W σ G qs t then some .switch else none := rfl

/-- A query is entered when its guard passed, even when its answer stops the process. -/
def EnteredQuery {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) (t : ℕ) : Prop :=
  t < (windowQueries W).length ∧ t < (firstStop W σ).1.depth

def WindowFail {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  {σ | (firstStop W σ).2 = .failure ∨ (firstStop W σ).2 = .badSingleton}

def MergerStop {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  {σ | (firstStop W σ).2 = .merger}

def SwitchStop {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  {σ | (firstStop W σ).2 = .switch}

def Survives {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  {σ | (firstStop W σ).2 = .endOfWindow}

/-- Survival through the tests at a query depth, with the end of the window
recorded only after the final tests have passed. -/
def SurvivesThrough {n : ℕ} (W : WindowData n) (t : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | σ ∈ Survives W ∨ t < (firstStop W σ).1.depth}

def ClosedAtStart {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ClosedComponent (startGraph W σ) W.mark₁}

def answer {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : WindowQuery n) : Fin n :=
  match q.2 with
  | none => σ.symm q.1
  | some i => σ i

def IsTailQuery {n : ℕ} (G : PartialGraph n) (v : Fin n) (q : WindowQuery n) : Prop :=
  q.2 = none ∧ openTail G v = some q.1

def IsDeterministicQuery {n : ℕ} (G : PartialGraph n) (v : Fin n) (q : WindowQuery n) : Prop :=
  IsTailQuery G v q ∨ ∃ i, q.2 = some i ∧ openHead G v = some i

def IsIncidence {n : ℕ} (G : PartialGraph n) (v : Fin n) (q : WindowQuery n)
    (a : Fin n) : Prop :=
  match q.2 with
  | none => openHead G v = some a
  | some _ => openTail G v = some a

/-- Counts in Steps 3 and 4 use only entered queries, including a final answer. -/
noncomputable def countEntered {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (test : PartialGraph n → WindowQuery n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (windowQueries W).length =>
    EnteredQuery W σ t.val ∧ test (stateAt σ (startGraph W σ) (windowQueries W) t.val)
      ((windowQueries W).get t)).card

noncomputable def Q {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  countEntered W σ fun G q => IsTailQuery G v q

noncomputable def D {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  countEntered W σ fun G q => IsDeterministicQuery G v q

noncomputable def jumpCount {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) : ℕ :=
  countEntered W σ fun G q => IsTailQuery G v q ∧ answer σ q ∈ singletonAnswers W G q

noncomputable def successCount {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (secondary : Bool) : ℕ :=
  countEntered W σ fun G q =>
    q.2.isSome = secondary ∧ IsDeterministicQuery G v q ∧ answer σ q ∈ singletonAnswers W G q

noncomputable def incidenceCount {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n))
    (v : Fin n) (secondary : Bool) : ℕ :=
  countEntered W σ fun G q => q.2.isSome = secondary ∧ IsIncidence G v q (answer σ q)

noncomputable def primaryLength (w : ℝ) : ℕ := ⌈(2 / 3 : ℝ) * w * Real.log w⌉₊

noncomputable def secondaryLength (arr : Arrangement) (w : ℝ) : ℕ :=
  if arr = .fastFirst then 0 else ⌈3 * w * Real.log (Real.log w)⌉₊

noncomputable def windowLength (w : ℝ) : ℕ := ⌊Real.rpow w (19 / 10)⌋₊

noncomputable def intervalLength (arr : Arrangement) (w : ℝ) : ℕ :=
  primaryLength w + secondaryLength arr w

def GoodStart {n : ℕ} (arr : Arrangement) (b : Fin n → ℕ) (M₁ j : ℕ) : Prop :=
  ∀ i, IsPrimaryRow arr i → j < nominalRank arr i → j - M₁ ≤ b i

/-- Starting cuts in chronological order, omitting the final incomplete interval. -/
def startCuts (checkpoint N length : ℕ) : List ℕ :=
  (List.range (N / length)).map fun k => checkpoint - k * length

noncomputable def goodCuts {n : ℕ} (arr : Arrangement) (b : Fin n → ℕ)
    (M₁ : ℕ) (starts : List ℕ) : List ℕ := by
  classical
  exact starts.filter fun j => decide (GoodStart arr b M₁ j)

noncomputable def goodStartCount {n : ℕ} (W : WindowData n) : ℕ :=
  (goodCuts W.arr W.b (primaryLength W.w)
    (startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w))).length

def UpperDeadlines {n : ℕ} (arr : Arrangement) (R M₂ : ℕ) (b : Fin n → ℕ) : Prop :=
  arr = .fastLast → ∀ j : Fin n, (n : ℝ) / 2 + R ≤ (index j : ℝ) → index j ≤ n - R →
    ∀ i : Fin n, index j < index i → b i ≤ n - index j + M₂

/-- The original secondary heads, captured at the tested starting cut. -/
noncomputable def originalSecondaryHeads {n : ℕ} (W : WindowData n) (G : PartialGraph n) :
    List (Fin n) :=
  if W.arr = .fastLast then
    ([openHead G W.mark₁, openHead G W.mark₂].filterMap id).filter (fun i => W.rows i == 1)
  else []

/-- A prescribed secondary answer is determined by the root graph and schedule. -/
def IsPrescription {n : ℕ} (heads : List (Fin n)) (q : WindowQuery n) : Prop :=
  ∃ i ∈ heads, q.2 = some i

def AvoidsHeads {n : ℕ} (W : WindowData n) (G : PartialGraph n) (a : Fin n) : Prop :=
  openHead G W.mark₁ ≠ some a ∧ openHead G W.mark₂ ≠ some a

/-- Allowed live answers of Step 6. The list of prescriptions is fixed at the root. -/
def AllowedAnswer {n : ℕ} (W : WindowData n) (heads : List (Fin n)) (G : PartialGraph n)
    (q : WindowQuery n) (a : Fin n) : Prop :=
  match q.2 with
  | none => AvoidsHeads W G a
  | some _ => IsPrescription heads q → a ∈ singletonAnswers W G q

noncomputable def answerFactor {n : ℕ} (W : WindowData n) (heads : List (Fin n))
    (start M₂ : ℕ) (q : WindowQuery n) : ℝ := by
  classical
  exact match q.2 with
  | none => if start - M₂ < index q.1 then 1 - 40 / (19 * W.w) else 1 - 20 / (19 * W.w)
  | some _ => if IsPrescription heads q then W.p₀ / 2 else 1

noncomputable def intervalBound (arr : Arrangement) (p₀ w : ℝ) (M₁ M₂ : ℕ) : ℝ :=
  let suffix := (1 - 20 / (19 * w)) ^ M₁
  if arr = .fastFirst then suffix else (p₀ / 2) ^ 2 * (1 - 40 / (19 * w)) ^ M₂ * suffix

/-- A bound usable in both arrangements for the premature merger terms. -/
noncomputable def mergerBound (arr : Arrangement) (p₀ w : ℝ) (N R : ℕ) : ℝ :=
  let H : ℝ := (N + 2 * R : ℕ)
  if arr = .fastFirst then 8 / (p₀ * w) * (H / w + 2)
  else 8 / (p₀ * w) * (2 + 2 / w * (2 * H + (⌈2 * w⌉₊ : ℕ) + 1))

/-- The coarse deadline fibres of Lemma 10.1(a), stored in the bounded range
of the deadline counts. -/
def DeadlineFibres (n : ℕ) (arr : Arrangement) (d : ℝ) : Prop :=
  ∀ (b : Fin n → Fin (n + 1)) (π : Equiv.Perm (Fin n)),
    let μ := deadlineLaw n arr d
    chance μ {tx | rankMap tx.1 = π ∧ finiteDeadlines tx = b} =
      chance μ {tx | finiteDeadlines tx = b} *
      chance (uniformOn {σ | respectsDeadlines (fun i => (b i).val) σ}) {π}

def fibre {n : ℕ} (W : WindowData n) : Set (Equiv.Perm (Fin n)) :=
  deadlineCompletions W.b (windowPart W.arr) W.rows (emptyGraph n)

noncomputable def fibreLaw {n : ℕ} (W : WindowData n) : Measure (Equiv.Perm (Fin n)) :=
  uniformOn (fibre W)

noncomputable def windowState {n : ℕ} (W : WindowData n) (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    PartialGraph n :=
  stateAt σ (startGraph W σ) (windowQueries W) t

/-- The initial data and the revealed graph are the information at a node. -/
def graphNode {n : ℕ} (W : WindowData n) (t : ℕ) (H : PartialGraph n) :
    Set (Equiv.Perm (Fin n)) :=
  {σ | windowState W σ t = H}

/-- The answers already known to enter an abstract query node. -/
def prefixNode {Ω α : Type*} (ans : ℕ → Ω → α) (t : ℕ) (ω : Ω) : Set Ω :=
  {ω' | ∀ u < t, ans u ω' = ans u ω}

def PrefixObservable {Ω α : Type*} (ans : ℕ → Ω → α) (t : ℕ) (E : Set Ω) : Prop :=
  ∀ ω ω', ω' ∈ prefixNode ans t ω → (ω' ∈ E ↔ ω ∈ E)

/-- A stopped branch passes subsequent positions automatically. A live
position requires an allowed answer, even if that answer produces a stop. -/
def Retained {Ω : Type*} (stopped allowed : ℕ → Set Ω) (start finish : ℕ) : Set Ω :=
  {ω | ∀ t, start ≤ t → t < finish → ω ∈ stopped t ∨ ω ∈ allowed t}

/-- Retained histories in one interval, rooted at its original two heads. -/
def intervalRetained {n : ℕ} (W : WindowData n) (heads : List (Fin n))
    (start finish : ℕ) : Set (Equiv.Perm (Fin n)) :=
  Retained (fun t => (SurvivesThrough W t)ᶜ)
    (fun t => {σ | ∃ h : t < (windowQueries W).length,
      let q := (windowQueries W).get ⟨t, h⟩
      AllowedAnswer W heads (stateAt σ (startGraph W σ) (windowQueries W) t) q (answer σ q)})
    start finish

/-- A cut and its tested ending cut, expressed as query depths. -/
noncomputable def goodIntervals {n : ℕ} (W : WindowData n) : List (ℕ × ℕ) := by
  classical
  let length := intervalLength W.arr W.w
  let qs := windowQueries W
  exact (goodCuts W.arr W.b (primaryLength W.w) (startCuts (W.s₂ - W.R) W.N length)).map
    fun j => (cutDepth qs j, cutDepth qs (j - length))

/-- The simultaneous clock and singleton events used for unconditional errors. -/
def GoodEvent {n : ℕ} (arr : Arrangement) (A₂ B₁ K d p₀ : ℝ) : Set (DeadlineSample n) :=
  let w := width d
  let R := windowR K d
  {tx |
    (∀ j : Fin n, CentringRange B₁ d j → CentredAt A₂ d tx.1 j) ∧
    (arr = .fastLast → ∀ j : Fin (n / 2), CentringRange B₁ d j →
      CentredAt A₂ d (tx.1 ∘ highLabel) j) ∧
    (∀ j : Fin n, (R : ℝ) / 4 ≤ (index j : ℝ) → (index j : ℝ) ≤ n - (R : ℝ) / 4 →
      CandidateCount w (activeCount tx (orderedTime tx.1 j))) ∧
    (∀ i : Fin n,
      |(index (rankMap tx.1 i) : ℝ) - nominalRank arr i| ≤ (R : ℝ) / 20 ∧
      |(deadlinesFrom (deadlineObservation tx) i : ℝ) - nominalRank arr i| ≤ (R : ℝ) / 20) ∧
    UpperDeadlines arr R (secondaryLength arr w) (deadlinesFrom (deadlineObservation tx)) ∧
    SingletonSupply arr K d p₀ tx}

end LuceCycles.TwoPaths
