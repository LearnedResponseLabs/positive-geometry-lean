-- SPDX-License-Identifier: Apache-2.0
import LuceCycles

/-!
# Comparison targets of the third proving round

Comparison declarations; do not edit. The accepted statements are in `LuceCycles.Statements`.

- `prop_odd_b` is Proposition 9.2(b), the second conjunct of the accepted Proposition 9.2. The
  theorem after it checks, by definitional unfolding, that it is exactly that conjunct.
- `lem_multiswitch_hypotheses` says that the hypotheses of Lemma 10.3 can all hold at once, with an
  omitted edge fixed by the conditioning (the case `fixed = some (i, j)`), at least three heads, and
  deadlines that exclude a completion of the observed graph in the given allotment. Its conjuncts
  before `3 ≤ r` are copied from the statement's text, in the case `fixed = some (i, j)`, with the
  bound variables of the three clauses on heads renamed (`a`, `c`, `j'`), since `i` and `j` name the
  fixed edge.
-/

open MeasureTheory

namespace LuceCycles.Tier3

/-- Proposition 9.2(b): the second conjunct of `LuceCycles.Statements.prop_odd`. -/
def prop_odd_b : Prop :=
  ∃ W C : ℝ, 0 < W ∧ 0 < C ∧ ∀ (n : ℕ) (d : ℝ),
    0 < n → slopeRange d → W ≤ width d →
      (∫ σ, (oddPoints σ : ℝ) ∂permLaw n .fastLast d) ≤ C * width d ^ 2

/-- `prop_odd_b` is the second conjunct of the accepted Proposition 9.2. -/
theorem prop_odd_b_of_prop_odd : Statements.prop_odd → prop_odd_b :=
  fun h => h.2

/-- Lemma 10.3: its hypotheses can all hold with an omitted edge fixed by the conditioning, at
least three heads, and deadlines that exclude a completion of the observed graph. -/
def lem_multiswitch_hypotheses : Prop :=
  ∃ (n r : ℕ) (b part rows : Fin n → ℕ) (G : PartialGraph n) (i j : Fin n)
    (heads : Fin r → Fin n) (p : ℕ),
    let observed := combineGraphs G ⟨fun u => if u = i then some j else none⟩
    let S := deadlineCompletions b part rows observed
    S.Nonempty ∧ FreeLabel G i ∧ FreeSlot G j ∧
    (∀ a, FreeLabel observed (heads a) ∧ rows (heads a) = p) ∧
    (∀ a c, a ≠ c → ¬ SameComponent G (heads a) (heads c)) ∧
    (∀ j', part j' = p → FreeSlot observed j' → ∀ a, index j' ≤ b (heads a)) ∧
    3 ≤ r ∧
    ∃ σ ∈ completions observed, allottedPart part σ = rows ∧ ¬ respectsDeadlines b σ

end LuceCycles.Tier3
