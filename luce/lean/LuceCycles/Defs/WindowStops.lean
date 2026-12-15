-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.NoClosure

open MeasureTheory

namespace LuceCycles

/-- Section 10.3. A primary query carries its rank, and a secondary query
carries the cut's primary rank and the row being queried. -/
abbrev WindowQuery (n : ℕ) := Fin n × Option (Fin n)

/-- Section 10.3. The top-down query schedule for H cuts, with fixed label order
within each secondary batch. -/
def shortWindowQueries {n : ℕ} (arr : Arrangement) (b rows : Fin n → ℕ)
    (start H : ℕ) : List (WindowQuery n) :=
  ((List.finRange n).reverse.filter (fun j =>
    decide (index j ≤ start ∧ start < index j + H))).flatMap fun j =>
    let secondary :=
      if arr = .fastLast then (List.finRange n).filter (fun i =>
        decide (rows i = 1 ∧ b i = n + 1 - index j)) else []
    (j, none) :: secondary.map (fun i => (j, some i))

/-- Lemma 10.6, stop (iv) of its proof. The initial schedule test.
The number of secondary queries is measurable from the deadlines and allotment. -/
def ShortSchedulePass {n : ℕ} (arr : Arrangement) (w : ℝ) (H : ℕ)
    (queries : List (WindowQuery n)) : Prop :=
  arr = .fastFirst ∨ (queries.filter fun query => query.2.isSome).length ≤ ⌈H + 2 * w⌉₊

/-- Section 10.3. Entering a query reveals its actual edge, as a row
or column query according to the scheduled part. -/
noncomputable def revealWindowQuery {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : PartialGraph n)
    (query : WindowQuery n) : PartialGraph n :=
  match query.2 with
  | none => extendGraph G σ (fun _ r => r = query.1)
  | some i => extendGraph G σ (fun i' _ => i' = i)

/-- Lemma 10.6, stop (iv) of its proof. The local supply checks and the fast-last tests.
The checkpoint is the marked-path checkpoint from the ambient exposure. -/
def WindowQueryPass {n : ℕ} (arr : Arrangement) (w p₀ : ℝ) (b rows : Fin n → ℕ)
    (mark : Fin n) (checkpoint : ℕ) (G : PartialGraph n) (query : WindowQuery n) : Prop :=
  let j := index query.1
  (match query.2 with
    | none =>
      let C := eligibleRows b rows G 0 j
      CandidateCount w C.ncard ∧
        p₀ * w ≤ (Set.ncard {i ∈ C | IsSingleton G i ∧
          if arr = .fastFirst then (index i : ℝ) ≤ (j : ℝ) - w else index i ≤ n / 2} : ℝ)
    | some _ =>
      let C := eligibleRanks (windowPart arr) G 1 (n + 1 - j)
      CandidateCount w C.ncard ∧
        p₀ * w ≤ (Set.ncard {r ∈ C | index r ≤ n / 2 ∧ IsSingleton G r ∧
          r ∈ eligibleRows b rows G 0 (j - 1)} : ℝ)) ∧
  (arr = .fastLast →
    (query.2 = none → j = checkpoint → ¬ FreeSlot G mark) ∧
    ∀ h, openHead G mark = some h →
      (index h ≤ n / 2 ∧ rows h = 0) ∨ (n - n / 2 < index h ∧ rows h = 1))

/-- For a bound on closures in a short window. Closure during the query sequence,
with every test before and including the closing query passing. -/
def ClosesBeforeWindowStop {n : ℕ} (arr : Arrangement) (w p₀ : ℝ)
    (b rows : Fin n → ℕ) (mark : Fin n) (checkpoint H : ℕ)
    (G : PartialGraph n) (queries : List (WindowQuery n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  let before := fun t => (queries.take t).foldl (revealWindowQuery σ) G
  ¬ ClosedComponent G mark ∧ ShortSchedulePass arr w H queries ∧
    ∃ t < queries.length,
      (∀ u : Fin queries.length, u.val ≤ t →
        WindowQueryPass arr w p₀ b rows mark checkpoint (before u.val) (queries.get u)) ∧
      ClosedComponent (before (t + 1)) mark

end LuceCycles
