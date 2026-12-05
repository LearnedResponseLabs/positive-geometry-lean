-- SPDX-License-Identifier: Apache-2.0
import LuceCycles

/-!
# Comparison targets of the group-2 proof collection: the hypotheses can hold

Comparison declarations; do not edit. The accepted statements are
in `LuceCycles.Statements`. Each proposition below says that the hypotheses of one of the four
group-2 statements can all hold at once, together with what makes its conclusion say something:
marks in open components, a bound below one, a law that is not uniform, or deadlines that exclude
a completion. Each conjunct before the added ones is copied from the statement's text.
-/

open MeasureTheory

namespace LuceCycles.Tier2

/-- Lemma 4.2: its hypotheses can all hold, with at least two external slots, two open marks in
different components, and both of its bounds below one. -/
def lem_block_hypotheses : Prop :=
  ∃ (n b : ℕ) (G : PartialGraph n) (rows slots : Finset (Fin n))
    (μ : Measure (Equiv.Perm (Fin n))) (K : ℝ), IsProbabilityMeasure μ ∧
    1 ≤ b ∧ b ≤ (externalSlots G rows slots).card ∧
    (∀ i ∈ rows, FreeLabel G i) ∧ (∀ j ∈ slots, FreeSlot G j) ∧
    SupportedBy μ {σ ∈ completions G | σ '' (rows : Set (Fin n)) = slots} ∧
    SwitchBound μ G rows slots K ∧
    2 ≤ b ∧ K / b < 1 ∧ K / b + K / ((b : ℝ) - 1) < 1 ∧
    ∃ s t, ¬ ClosedComponent G s ∧ ¬ ClosedComponent G t ∧ ¬ SameComponent G s t

/-- Lemma 4.3: its hypotheses can all hold, with a slot left to expose, two open marks in
different components, and its bound below one. -/
def lem_holdback_hypotheses : Prop :=
  ∃ (n m k : ℕ) (G : PartialGraph n) (held : Finset (Fin n))
      (μ : Measure (Equiv.Perm (Fin n))) (K : ℝ), IsProbabilityMeasure μ ∧
    1 ≤ k ∧ k ≤ m ∧ held.card = k ∧
    Set.ncard {j | FreeSlot G j} = m ∧ (∀ j ∈ held, FreeSlot G j) ∧
    SupportedBy μ (completions G) ∧
    SwitchBound μ G {i | FreeLabel G i} {j | FreeSlot G j} K ∧
    k < m ∧ holdbackBound K k < 1 ∧
    ∃ s t, ¬ ClosedComponent G s ∧ ¬ ClosedComponent G t ∧ ¬ SameComponent G s t

/-- Lemma 4.4: the hypotheses of both parts can hold for one law that is not the uniform law on
the completions, with two open marks in different components. -/
def lem_final_hypotheses : Prop :=
  ∃ (n k : ℕ) (G : PartialGraph n) (μ : Measure (Equiv.Perm (Fin n))) (ε K : ℝ),
    IsProbabilityMeasure μ ∧ SupportedBy μ (completions G) ∧
    Set.ncard {i | FreeLabel G i} = k ∧ Set.ncard {j | FreeSlot G j} = k ∧
    (∀ π ∈ completions G, ∀ σ ∈ completions G,
      RatioBound (Real.exp ε) (chance μ {π}) (chance μ {σ})) ∧
    μ ≠ uniformCompletion G ∧
    1 ≤ K ∧ SwitchBound μ G {i | FreeLabel G i} {j | FreeSlot G j} K ∧
    ∃ s t, ¬ ClosedComponent G s ∧ ¬ ClosedComponent G t ∧ ¬ SameComponent G s t

/-- Lemma 10.2: its hypotheses can all hold with an omitted edge fixed by the conditioning (the
case `fixed = some (i, j)`), and with deadlines that exclude a completion of the observed graph
in the given allotment. -/
def lem_switch_hypotheses : Prop :=
  ∃ (n : ℕ) (b part rows : Fin n → ℕ) (G : PartialGraph n) (i j h₁ h₂ : Fin n),
    let observed := combineGraphs G ⟨fun u => if u = i then some j else none⟩
    let S := deadlineCompletions b part rows observed
    S.Nonempty ∧ FreeLabel G i ∧ FreeSlot G j ∧
    FreeLabel observed h₁ ∧ FreeLabel observed h₂ ∧ ¬ SameComponent G h₁ h₂ ∧
    rows h₁ = rows h₂ ∧
    (∀ j', part j' = rows h₁ → FreeSlot observed j' → index j' ≤ b h₁ ∧ index j' ≤ b h₂) ∧
    ∃ σ ∈ completions observed, allottedPart part σ = rows ∧ ¬ respectsDeadlines b σ

end LuceCycles.Tier2
