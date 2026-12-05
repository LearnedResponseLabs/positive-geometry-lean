-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Defs
import LuceCycles.Statements.Section10

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LuceCycles.TwoPaths

section InitialLaw

def DeadlineFibresOf : Prop :=
  Statements.lem_deadlines →
    ∀ n arr d, 2 ≤ n → slopeRange d → DeadlineFibres n arr d

def ChanceEqSumFibres : Prop :=
  ∀ n arr d, DeadlineFibres n arr d →
    ∀ E : Equiv.Perm (Fin n) → (Fin n → ℕ) → Prop,
      let μ := deadlineLaw n arr d
      let part := windowPart (n := n) arr
      chance μ {tx | E (rankMap tx.1) (deadlinesFrom (deadlineObservation tx))} =
        ∑ b : Fin n → Fin (n + 1), ∑ ρ : Fin n → Fin 3,
          let rows := fun i => (ρ i).val
          let deadlines := fun i => (b i).val
          chance μ {tx | finiteDeadlines tx = b ∧ allottedPart part (rankMap tx.1) = rows} *
            chance (uniformOn (deadlineCompletions deadlines part rows (emptyGraph n)))
              {σ | E σ deadlines}

def TwoPathsAsymptotics : Prop :=
  ∀ (K B₁ p₀ : ℝ), 0 < K → 0 < B₁ → 0 < p₀ →
    ∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
      let w := fun k => width (d (k + 1))
      let R := fun k => windowR K (d (k + 1))
      let N := fun k => windowLength (w k)
      let M₁ := fun k => primaryLength (w k)
      let M₂ := fun k => secondaryLength arr (w k)
      let length := fun k => intervalLength arr (w k)
      let δ := fun k => intervalBound arr p₀ (w k) (M₁ k) (M₂ k)
      Tendsto w atTop atTop ∧
      (∃ B > (0 : ℝ), ∀ᶠ k in atTop, (k + 1 : ℕ) ≤ B * w k ^ 2) ∧
      Tendsto (fun k => (N k : ℝ) / w k ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => (R k : ℝ) / w k ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => mergerBound arr p₀ (w k) (N k) (R k)) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, Real.rpow (w k) (-(4 / 5 : ℝ)) ≤ δ k ∧ δ k ≤ 1) ∧
      Tendsto (fun k => ((N k / length k : ℕ) / 2 - 3 : ℝ) *
        Real.rpow (w k) (-(4 / 5 : ℝ))) atTop atTop ∧
      (∀ᶠ k in atTop, ∀ s₂ : ℕ,
        (∀ j : ℤ, (s₂ : ℤ) - R k - N k ≤ j → j ≤ (s₂ : ℤ) + R k →
          SupplyRange arr (k + 1) (R k) j) →
        let starts := startCuts (s₂ - R k) (N k) (length k)
        (starts.filter (fun j => decide ((j : ℝ) - M₁ k < B₁ * w k))).length ≤ 3)

end InitialLaw

section Exposure

def ScheduleConsistency : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n)),
    0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    (∀ j, W.s₂ - W.R - W.N ≤ j → j ≤ W.s₂ + W.R →
      windowState W σ (cutDepth (windowQueries W) j) = cutGraph W.arr j W.b σ) ∧
    (windowState W σ (windowQueries W).length =
      cutGraph W.arr (W.s₂ - W.R - W.N) W.b σ) ∧
    (∀ t : Fin (windowQueries W).length,
      let q := (windowQueries W).get t
      let H := windowState W σ t.val
      match q.2 with
      | none =>
        H = cutGraph W.arr (index q.1) W.b σ ∧
        windowPart W.arr q.1 = 0 ∧ FreeSlot H q.1 ∧
        (∀ r, windowPart W.arr r = 0 → FreeSlot H r → index r ≤ index q.1) ∧
        FreeLabel H (answer σ q)
      | some i =>
        W.arr = .fastLast ∧ H = secondaryGraph q.1 i W.b σ ∧
        W.rows i = 1 ∧ W.b i = n + 1 - index q.1 ∧ FreeLabel H i ∧
        (∀ u, W.rows u = 1 → FreeLabel H u → W.b i ≤ W.b u) ∧
        FreeSlot H (answer σ q))

def GoodIntervalsOrder : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ),
    0 < W.R → 0 < intervalLength W.arr W.w → WindowRange W s₁ →
    (goodIntervals W).length = goodStartCount W ∧
    (goodIntervals W).Pairwise (fun a b => a.2 ≤ b.1) ∧
    ∀ I ∈ goodIntervals W, I.1 < I.2 ∧ I.2 ≤ (windowQueries W).length

def WindowNodeLaw : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (t : ℕ) (σ : Equiv.Perm (Fin n)),
    0 < W.R → WindowRange W s₁ → t ≤ (windowQueries W).length → σ ∈ fibre W →
    let H := windowState W σ t
    let S := deadlineCompletions W.b (windowPart W.arr) W.rows H
    fibre W ∩ graphNode W t H = S ∧
      ∀ E, chance (fibreLaw W) (graphNode W t H ∩ E) =
        chance (fibreLaw W) (graphNode W t H) * chance (uniformOn S) E

def WindowTestsObservable : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ t : ℕ) (σ π : Equiv.Perm (Fin n)),
    0 < W.R → WindowRange W s₁ → t ≤ (windowQueries W).length →
    σ ∈ fibre W → π ∈ fibre W → windowState W σ t = windowState W π t →
    (σ ∈ SurvivesThrough W t ↔ π ∈ SurvivesThrough W t) ∧
    (EnteredQuery W σ t ↔ EnteredQuery W π t) ∧
    (σ ∉ SurvivesThrough W t → firstStop W σ = firstStop W π)

def QueryUniformity : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    let H := windowState W σ t.val
    let q := (windowQueries W).get t
    let S := deadlineCompletions W.b (windowPart W.arr) W.rows H
    ∀ E : Set (Fin n), chance (uniformOn S) {π | answer π q ∈ E} =
      ((candidates W H q ∩ E).ncard : ℝ) / (candidates W H q).ncard

def SpecifiedAnswerBound : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → 0 < W.w → WindowRange W s₁ → σ ∈ fibre W → EnteredQuery W σ t.val →
    let H := windowState W σ t.val
    let q := (windowQueries W).get t
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H)
    ∀ a, chance ν {π | answer π q = a} ≤ 20 / (19 * W.w) ∧
      chance ν {π | answer π q = a} ≤ 2 / W.w

def SingletonAnswerBound : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → 0 < W.w → 0 < W.p₀ → WindowRange W s₁ → σ ∈ fibre W →
    EnteredQuery W σ t.val →
    let H := windowState W σ t.val
    let q := (windowQueries W).get t
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H)
    W.p₀ / 2 ≤ chance ν {π | answer π q ∈ singletonAnswers W H q}

def AvoidanceBound : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → 0 < W.w → WindowRange W s₁ → σ ∈ fibre W → EnteredQuery W σ t.val →
    let H := windowState W σ t.val
    let q := (windowQueries W).get t
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H)
    ∀ (B : Set (Fin n)) (k : ℕ), (B ∩ candidates W H q).ncard ≤ k →
      1 - 20 * k / (19 * W.w) ≤ chance ν {π | answer π q ∉ B}

end Exposure

section FiniteTrees

def PaddedLowerBound : Prop :=
  ∀ (Ω α : Type*) [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ans : ℕ → Ω → α)
    (root : Set Ω) (stopped allowed : ℕ → Set Ω) (a : ℕ → ℝ) (start finish : ℕ),
    start ≤ finish → Monotone stopped →
    (∀ t, PrefixObservable ans t (stopped t)) →
    (∀ t, PrefixObservable ans (t + 1) (allowed t)) →
    (∀ t, start ≤ t → t < finish → a t ∈ Set.Icc (0 : ℝ) 1) →
    (∀ t, start ≤ t → t < finish → ∀ ω ∈ root ∩ Retained stopped allowed start t,
      ω ∉ stopped t →
      let node := root ∩ prefixNode ans t ω
      a t * chance μ node ≤ chance μ (node ∩ allowed t)) →
    root ∩ Retained stopped allowed start finish ⊆ stopped finish →
    (∏ t ∈ Finset.Ico start finish, a t) * chance μ root ≤
      chance μ (root ∩ stopped finish)

def ConditionalChain : Prop :=
  ∀ (Ω α : Type*) [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ans : ℕ → Ω → α)
    (root : Set Ω) (surviving : ℕ → Set Ω) (intervals : List (ℕ × ℕ))
    (finish : ℕ) (δ : ℝ),
    δ ∈ Set.Icc (0 : ℝ) 1 → Antitone surviving →
    (∀ t, PrefixObservable ans t (surviving t)) →
    intervals.Pairwise (fun a b => a.2 ≤ b.1) →
    (∀ I ∈ intervals, I.1 ≤ I.2 ∧ I.2 ≤ finish) →
    (∀ I ∈ intervals, ∀ ω ∈ root ∩ surviving I.1,
      let node := root ∩ prefixNode ans I.1 ω
      chance μ (node ∩ surviving I.2) ≤ (1 - δ) * chance μ node) →
    chance μ (root ∩ surviving finish) ≤ (1 - δ) ^ intervals.length * chance μ root

def OpportunitySum : Prop :=
  ∀ (Ω α : Type*) [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ans : ℕ → Ω → α)
    (L J : ℕ → Set Ω) (m : ℕ) (a : ℝ),
    (∀ t < m, PrefixObservable ans t (L t)) →
    ((∀ t < m, ∀ ω ∈ L t,
        a * chance μ (prefixNode ans t ω) ≤ chance μ (prefixNode ans t ω ∩ J t)) →
      a * (∑ t ∈ Finset.range m, chance μ (L t)) ≤
        ∑ t ∈ Finset.range m, chance μ (L t ∩ J t)) ∧
    ((∀ t < m, ∀ ω ∈ L t,
        chance μ (prefixNode ans t ω ∩ J t) ≤ a * chance μ (prefixNode ans t ω)) →
      (∑ t ∈ Finset.range m, chance μ (L t ∩ J t)) ≤
        a * (∑ t ∈ Finset.range m, chance μ (L t)))

def FirstStopPartition : Prop :=
  ∀ (Ω ι : Type*) [Fintype Ω] [Fintype ι] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (same closed fail merger survives : Set Ω) (switchNodes : ι → Set Ω),
    Pairwise (fun i j => Disjoint (switchNodes i) (switchNodes j)) →
    (∀ i, switchNodes i ⊆ closedᶜ ∧
      chance μ (switchNodes i ∩ same) = (1 / 2 : ℝ) * chance μ (switchNodes i)) →
    same ⊆ fail ∪ merger ∪ survives ∪ ⋃ i, switchNodes i →
    chance μ same ≤ (1 / 2 : ℝ) * (1 - chance μ closed) +
      chance μ fail + chance μ merger + chance μ survives

end FiniteTrees

section MarkedPaths

def HeadTailUpdate : Prop :=
  ∀ {n : ℕ} (G : PartialGraph n) (σ : Equiv.Perm (Fin n)) (i r v h l : Fin n),
    σ ∈ completions G → σ i = r → FreeLabel G i → FreeSlot G r →
    openHead G v = some h → openTail G v = some l →
    let H := extendGraph G σ (fun u _ => u = i)
    (ClosedComponent H v ↔ i = h ∧ r = l) ∧
    (i = h → r ≠ l → openHead H v = openHead G r ∧ openTail H v = some l) ∧
    (i ≠ h → r = l → openTail H v = openTail G i ∧ openHead H v = some h) ∧
    (i ≠ h → r ≠ l → openHead H v = some h ∧ openTail H v = some l)

def MarkedIncomingGeometry : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n)),
    0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    let qs := windowQueries W
    let checkpoint := cutDepth qs (W.s₂ - W.R)
    σ ∈ SurvivesThrough W checkpoint →
    (∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∀ j,
      W.s₂ - W.R - W.N ≤ j → j ≤ W.s₂ - W.R →
      let G := windowState W σ (cutDepth qs j)
      (∀ u, SameComponent G v u → ¬ IsSingleton G u) ∧
      (∀ h, openHead G v = some h → ∃ a, windowCoordinate W.arr h = some a ∧ j < a)) ∧
    (∀ t : Fin qs.length, checkpoint ≤ t.val →
      ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∀ h,
        openHead (windowState W σ t.val) v = some h →
        ∃ a, windowCoordinate W.arr h = some a ∧ index (qs.get t).1 ≤ a)

def NotSameCycleOfClosedSingleton : Prop :=
  ∀ {n : ℕ} (G : PartialGraph n) (σ : Equiv.Perm (Fin n)) (v₁ v₂ : Fin n),
    σ ∈ completions G → ClosedComponent G v₁ → IsSingleton G v₂ → ¬ σ.SameCycle v₁ v₂

def ClosureBeforeMerger : Prop :=
  ∀ {n : ℕ} (G : PartialGraph n) (σ : Equiv.Perm (Fin n)) (v₁ v₂ : Fin n),
    σ ∈ completions G → ¬ SameComponent G v₁ v₂ →
    (ClosedComponent G v₁ ∨ ClosedComponent G v₂) → ¬ σ.SameCycle v₁ v₂

def SwitchHalf : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (G : PartialGraph n),
    let S := deadlineCompletions W.b (windowPart W.arr) W.rows G
    S.Nonempty → ¬ SameComponent G W.mark₁ W.mark₂ → SwitchReady W G →
    chance (uniformOn S) {π | π.SameCycle W.mark₁ W.mark₂} = 1 / 2

def MergerNeedsOpportunity : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → WindowRange W s₁ → σ ∈ fibre W → EnteredQuery W σ t.val →
    (firstStop W σ = (.afterQuery t.val, .merger)) →
    let G := windowState W σ t.val
    let q := (windowQueries W).get t
    (IsDeterministicQuery G W.mark₁ q ∧ IsIncidence G W.mark₂ q (answer σ q)) ∨
    (IsDeterministicQuery G W.mark₂ q ∧ IsIncidence G W.mark₁ q (answer σ q))

def JumpsLe : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n)),
    W.arr = .fastFirst → 0 < W.R → 0 < W.w → WindowRange W s₁ → σ ∈ fibre W →
    ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)),
      (jumpCount W σ v : ℝ) ≤ (W.N + 2 * W.R : ℕ) / W.w + 2

def SuccessesLeIncidences : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n)),
    W.arr = .fastLast → 0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∀ secondary : Bool,
      successCount W σ v secondary ≤ 1 + incidenceCount W σ v (!secondary)

def LivePrimaryHeadCount : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n))
    (t : Fin (windowQueries W).length),
    0 < W.R → WindowRange W s₁ → σ ∈ fibre W → EnteredQuery W σ t.val →
    let G := windowState W σ t.val
    let q := (windowQueries W).get t
    q.2 = none →
    (∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)), ∀ h, openHead G v = some h → W.rows h = 0) →
    ({a | ¬ AvoidsHeads W G a} ∩ candidates W G q).ncard ≤ 1

def EndingSwitchFastFirst : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ j : ℕ) (σ : Equiv.Perm (Fin n)),
    W.arr = .fastFirst → 0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w) →
    GoodStart W.arr W.b (primaryLength W.w) j →
    let qs := windowQueries W
    let start := cutDepth qs j
    let finish := cutDepth qs (j - primaryLength W.w)
    σ ∈ SurvivesThrough W start → σ ∈ intervalRetained W [] start finish →
    σ ∉ SurvivesThrough W finish ∧
      (σ ∈ SurvivesThrough W (finish - 1) → SwitchReady W (windowState W σ finish))

def FastLastPrescriptions : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ j : ℕ) (σ : Equiv.Perm (Fin n)),
    W.arr = .fastLast → 0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w) →
    UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let qs := windowQueries W
    let start := cutDepth qs j
    let middle := cutDepth qs (j - secondaryLength W.arr W.w)
    let heads := originalSecondaryHeads W (windowState W σ start)
    σ ∈ SurvivesThrough W start →
    ((qs.drop start).take (middle - start)).countP
      (fun q => q.2.any fun i => heads.contains i) ≤ 2 ∧
    (∀ t : Fin qs.length, IsPrescription heads (qs.get t) → start ≤ t.val ∧ t.val < middle) ∧
    (σ ∈ intervalRetained W heads start middle → σ ∈ SurvivesThrough W middle →
      ∀ v ∈ ({W.mark₁, W.mark₂} : Set (Fin n)),
        ∃ h, openHead (windowState W σ middle) v = some h ∧ W.rows h = 0 ∧
          ((∃ i ∈ heads, openHead (windowState W σ start) v = some i) →
            j - secondaryLength W.arr W.w ≤ W.b h))

def EndingSwitchFastLast : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ j : ℕ) (σ : Equiv.Perm (Fin n)),
    W.arr = .fastLast → 0 < W.R → WindowRange W s₁ → σ ∈ fibre W →
    j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w) →
    GoodStart W.arr W.b (primaryLength W.w) j →
    UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let qs := windowQueries W
    let start := cutDepth qs j
    let finish := cutDepth qs (j - intervalLength W.arr W.w)
    let heads := originalSecondaryHeads W (windowState W σ start)
    σ ∈ SurvivesThrough W start → σ ∈ intervalRetained W heads start finish →
    σ ∉ SurvivesThrough W finish ∧
      (σ ∈ SurvivesThrough W (finish - 1) → SwitchReady W (windowState W σ finish))

end MarkedPaths

section ExceptionalEvents

def ScheduleGuardOfSupply : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (σ : Equiv.Perm (Fin n)),
    0 < W.R → 0 < W.w → WindowRange W s₁ → σ ∈ fibre W →
    (∀ t : Fin (windowQueries W).length,
      let q := (windowQueries W).get t
      q.2.isSome → CandidateCount W.w (candidates W (windowState W σ t.val) q).ncard) →
    SchedulePass W

def TestsPassOfGood : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ) (A₂ B₁ K d p₀ : ℝ) (tx : DeadlineSample n),
    2 ≤ W.R → slopeRange d → WindowRange W s₁ → W.R = windowR K d →
    W.w = width d → W.p₀ ≤ p₀ →
    W.b = deadlinesFrom (deadlineObservation tx) →
    W.rows = allottedPart (windowPart W.arr) (rankMap tx.1) →
    respectsDeadlines W.b (rankMap tx.1) →
    tx ∈ GoodEvent W.arr A₂ B₁ K d p₀ → rankMap tx.1 ∉ WindowFail W

def GoodStartsMarkov : Prop :=
  ∀ (A₂ B₁ K C c' : ℝ), 0 < C → WindowClockEstimates A₂ B₁ K C c' →
    ∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
    ∀ᶠ k : ℕ in atTop, ∀ s₂ : ℕ,
      let n := k + 1
      let dₙ := d n
      let w := width dₙ
      let R := windowR K dₙ
      let N := windowLength w
      let M₁ := primaryLength w
      let length := intervalLength arr w
      let starts := startCuts (s₂ - R) N length
      (∀ j : ℤ, (s₂ : ℤ) - R - N ≤ j → j ≤ (s₂ : ℤ) + R → SupplyRange arr n R j) →
      (starts.filter (fun j => decide ((j : ℝ) - M₁ < B₁ * w))).length ≤ 3 →
      chance (deadlineLaw n arr dₙ) {tx |
        let b := deadlinesFrom (deadlineObservation tx)
        ((goodCuts arr b M₁ starts).length : ℝ) <
          (N / length : ℕ) / 2 - 3} ≤
        2 * (C * Real.rpow w (-(1 / 3 : ℝ)) + C * Real.exp (-c' * w))

end ExceptionalEvents

section TwoMarkedPaths

def LiveIntervalAnswerBound : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ j : ℕ) (σ π : Equiv.Perm (Fin n)),
    0 < W.R → 3 ≤ W.w → 0 < W.p₀ → W.p₀ ≤ 2 → WindowRange W s₁ →
    σ ∈ fibre W → π ∈ fibre W →
    j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w) →
    GoodStart W.arr W.b (primaryLength W.w) j →
    UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let qs := windowQueries W
    let M₂ := secondaryLength W.arr W.w
    let start := cutDepth qs j
    let finish := cutDepth qs (j - intervalLength W.arr W.w)
    let H₀ := windowState W σ start
    let heads := originalSecondaryHeads W H₀
    σ ∈ SurvivesThrough W start → windowState W π start = H₀ →
    ∀ t : Fin qs.length, start ≤ t.val → t.val < finish → EnteredQuery W π t.val →
      π ∈ intervalRetained W heads start t.val →
      let H := windowState W π t.val
      let q := qs.get t
      let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows H)
      answerFactor W heads j M₂ q ≤ chance ν {π' | AllowedAnswer W heads H q (answer π' q)}

def GoodIntervalConditional : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ j : ℕ) (σ : Equiv.Perm (Fin n)),
    0 < W.R → 3 ≤ W.w → 0 < W.p₀ → W.p₀ ≤ 2 → WindowRange W s₁ → σ ∈ fibre W →
    j ∈ startCuts (W.s₂ - W.R) W.N (intervalLength W.arr W.w) →
    GoodStart W.arr W.b (primaryLength W.w) j →
    UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let qs := windowQueries W
    let start := cutDepth qs j
    let finish := cutDepth qs (j - intervalLength W.arr W.w)
    σ ∈ SurvivesThrough W start →
    let G := windowState W σ start
    let ν := uniformOn (deadlineCompletions W.b (windowPart W.arr) W.rows G)
    let δ := intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w)
    chance ν (SurvivesThrough W finish) ≤ 1 - δ

def GoodIntervalsChain : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ : ℕ),
    0 < W.R → 3 ≤ W.w → 0 < W.p₀ → W.p₀ ≤ 2 → WindowRange W s₁ →
    (fibre W).Nonempty → UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let δ := intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w)
    ∀ η : ℝ, 0 ≤ η → η ≤ δ →
      chance (fibreLaw W) (Survives W) ≤ (1 - η) ^ goodStartCount W

def FiniteCore : Prop :=
  ∀ {n : ℕ} (W : WindowData n) (s₁ g : ℕ),
    0 < W.R → 3 ≤ W.w → 0 < W.p₀ → W.p₀ ≤ 2 → WindowRange W s₁ →
    (fibre W).Nonempty → g ≤ goodStartCount W →
    UpperDeadlines W.arr W.R (secondaryLength W.arr W.w) W.b →
    let ν := fibreLaw W
    let δ := intervalBound W.arr W.p₀ W.w (primaryLength W.w) (secondaryLength W.arr W.w)
    chance ν {π | π.SameCycle W.mark₁ W.mark₂} ≤
      (1 / 2 : ℝ) * (1 - chance ν (ClosedAtStart W)) + chance ν (WindowFail W) +
        mergerBound W.arr W.p₀ W.w W.N W.R + (1 - δ) ^ g

def TwoPathsCore : Prop :=
  ∀ (A₂ B₁ K C c' p₀ : ℝ), 0 < A₂ → 0 < B₁ → 0 < K → 0 < C → 0 < c' → 0 < p₀ →
    (∀ n arr d, 2 ≤ n → slopeRange d → DeadlineFibres n arr d) →
    WindowClockEstimates A₂ B₁ K C c' → SupplyEstimate K p₀ →
    ∀ (d : ℕ → ℝ) (c : ℝ) (arr : Arrangement), InCriticalWindow d c →
      ∃ error : ℕ → ℝ, (∀ k, 0 ≤ error k) ∧ Tendsto error atTop (𝓝 0) ∧
      ∀ (k : ℕ) (v₁ v₂ : Fin (k + 1)) (s₁ s₂ : ℕ),
        let n := k + 1
        let dₙ := d n
        let R := windowR K dₙ
        let N := windowLength (width dₙ)
        windowCoordinate arr v₁ = some s₁ → windowCoordinate arr v₂ = some s₂ →
        s₂ < s₁ → s₂ + 3 * R < s₁ → SupplyRange arr n R s₁ →
        (∀ j : ℤ, (s₂ : ℤ) - R - N ≤ j → j ≤ (s₂ : ℤ) + R → SupplyRange arr n R j) →
        let μ := deadlineLaw n arr dₙ
        let closed := {tx | ClosedComponent
          (cutGraph arr (s₂ + R) (deadlinesFrom (deadlineObservation tx)) (rankMap tx.1)) v₁}
        chance μ {tx | (rankMap tx.1).SameCycle v₁ v₂} ≤
          (1 / 2 : ℝ) * (1 - chance μ closed) + error k

def LemTwoPathsOf : Prop :=
  Statements.lem_deadlines → Statements.lem_supply → Statements.lem_twopaths

end TwoMarkedPaths

end LuceCycles.TwoPaths
