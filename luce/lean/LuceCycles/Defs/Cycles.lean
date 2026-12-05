-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Clock
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Multiset.Sort

open MeasureTheory
open scoped BigOperators

namespace LuceCycles

/-- Sections 2 and 3.2. The vertices of the cycle containing the mark, including fixed points. -/
def markedCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) : Finset α :=
  Finset.univ.filter (σ.SameCycle s)

/-- Section 2. The number of vertices in the cycle containing the mark. -/
def cycleLength {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (s : α) : ℕ :=
  (markedCycle σ s).card

/-- Section 2. The multiset of cycle lengths, with a length of one for each fixed point. -/
def cycleLengths {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1

/-- Section 2. Decreasing cycle lengths, indexed from zero and padded by zeros. -/
def rankedLength {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (j : ℕ) : ℕ :=
  ((cycleLengths σ).sort (· ≥ ·))[j]?.getD 0

/-- Section 2. The largest cycle length `L₁`. -/
def largestCycle {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  rankedLength σ 0

/-- Section 2.4. The number of vertices belonging to odd cycles. -/
def oddPoints {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun s => cycleLength σ s % 2 = 1).card

/-- Section 2.4. The number of odd cycles. -/
def oddCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((cycleLengths σ).filter fun k => k % 2 = 1).card

/-- Section 2.1. The expected size of the cycle of a given label. -/
noncomputable def expectedCycle {n : ℕ} (a : Arrangement) (d : ℝ) (s : Fin n) : ℝ :=
  ∫ σ, (cycleLength σ s : ℝ) ∂permLaw n a d

/-- Sections 2.1 and 2.3. The bounds specifying a joint choice of absolute scale constants. -/
def scaleBounds (a A : ℝ) : Prop :=
  0 < a ∧ a ≤ A ∧
    ∀ (arr : Arrangement) (n : ℕ) (d : ℝ) (s : Fin n), 0 < n → slopeRange d →
      a * min ((d ^ 2)⁻¹) n ≤ expectedCycle arr d s ∧
        expectedCycle arr d s ≤ A * min ((d ^ 2)⁻¹) n

/-- Sections 9 and 10.6. The first `q` one-based labels viewed in `Fin n`. -/
def initialLabels (n q : ℕ) : Set (Fin n) := {i | i.val < q}

/-- Sections 9 and 10.6. The last `q` one-based labels. -/
def finalLabels (n q : ℕ) : Set (Fin n) := {i | n - q ≤ i.val}

/-- Sections 9 and 10.6. The two ends of the folded cut `O_q`. -/
def foldedLabels (n q : ℕ) : Set (Fin n) := initialLabels n q ∪ finalLabels n q

/-- Sections 9 and 10.6. A set of labels is preserved by the permutation. -/
def preserves {α : Type*} (σ : Equiv.Perm α) (S : Set α) : Prop := σ '' S = S

end LuceCycles
