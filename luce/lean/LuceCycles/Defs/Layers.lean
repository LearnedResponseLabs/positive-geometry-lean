-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Limits
import Mathlib.Data.Fin.Rev

open MeasureTheory
open scoped BigOperators

namespace LuceCycles

/-- Sections 3 and 8. One-based index of a label, rank or layer. -/
def index {n : ℕ} (i : Fin n) : ℕ := i.val + 1

/-- Section 8.1. The two colours `A` and `B` of each layer. -/
abbrev Coloured (m : ℕ) := Fin m ⊕ Fin m

/-- Section 8.1. The layer of a coloured vertex. -/
def layer {m : ℕ} (v : Coloured m) : Fin m := v.elim id id

/-- Section 8.1. The alternating permutation, with `r V r` on the A-to-B edges. -/
def twoColour {m : ℕ} (U V : Equiv.Perm (Fin m)) : Equiv.Perm (Coloured m) :=
  (Equiv.sumCongr (Fin.revPerm.trans (V.trans Fin.revPerm)) U).trans (Equiv.sumComm _ _)

/-- Section 8.1. Two independent copies of the fast-first map. -/
noncomputable def twoCopies (m : ℕ) (d : ℝ) :
    Measure (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
  (permLaw m .fastFirst d).prod (permLaw m .fastFirst d)

/-- Sections 6.4 and 8.1. Largest layer in the cycle of a mark. -/
def maxLayer {α : Type*} [Fintype α] [DecidableEq α] (coord : α → ℕ)
    (σ : Equiv.Perm α) (s : α) : ℕ :=
  (markedCycle σ s).sup coord

/-- Section 11.2. The upwards and downwards tail bounds for a layered cycle. -/
def DirectionalBounds {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    (μ : Measure Ω) (map : Ω → Equiv.Perm α) (coord : α → ℕ)
    (w a C : ℝ) : Prop :=
  ∀ (v : α) (H : ℕ),
    chance μ {ω | ∃ u ∈ markedCycle (map ω) v, coord v + H ≤ coord u} ≤
      C * Real.exp (-a * H / w ^ 2) ∧
    chance μ {ω | ∃ u ∈ markedCycle (map ω) v, (coord u : ℤ) ≤ (coord v : ℤ) - H} ≤
      C * Real.exp (-a * H / w ^ 2)

/-- Section 11.8. A cycle of the stipulated length confined to the interior layers. -/
def HasInteriorCycle {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (coord : α → ℕ) (q h : ℕ) (length : ℝ) : Prop :=
  ∃ v : α, length ≤ (cycleLength σ v : ℝ) ∧
    ∀ u ∈ markedCycle σ v, h + 1 ≤ coord u ∧ coord u ≤ q - h

/-- Section 11.8. The absolute constants and their shared local-cycle bound. -/
def LocalCycleBound (arr : Arrangement) (aH bH BH CH w₂ : ℝ) : Prop :=
  0 < aH ∧ 0 < bH ∧ 0 < BH ∧ 0 < CH ∧
  ∀ (d x : ℝ), slopeRange d → w₂ ≤ width d → 1 ≤ x →
    let w := width d
    let q := ⌈BH * x * w ^ 2⌉₊
    let h := q / 4
    let length := aH * x * w ^ 2
    bH * Real.exp (-CH * x) ≤
      match arr with
      | .fastFirst => chance (permLaw q .fastFirst d)
          {σ | HasInteriorCycle σ index q h length}
      | .fastLast => chance (twoCopies q d)
          {uv | HasInteriorCycle (twoColour uv.1 uv.2) (index ∘ layer) q h length}

/-- Sections 11.8–11.9. The local long-cycle hypothesis for one arrangement. -/
def LocalLongCycles (arr : Arrangement) : Prop :=
  ∃ aH bH BH CH w₂ : ℝ, LocalCycleBound arr aH bH BH CH w₂

/-- Section 11.6. The clock-order rank inside a block, offset to its original indices. -/
noncomputable def localRank {n : ℕ} (t : Clocks n) (q₀ q : ℕ) (i : Fin n) : ℕ := by
  classical
  exact q₀ + 1 + (Finset.univ.filter fun j : Fin n =>
    q₀ < index j ∧ index j ≤ q₀ + q ∧ (t j < t i ∨ (t j = t i ∧ j < i))).card

end LuceCycles
