-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Displacement
import LuceCycles.Defs.Window
import Mathlib.Analysis.Normed.Lp.lpSpace

open MeasureTheory
open scoped BigOperators

namespace LuceCycles

/-- Section 2 before Theorem 2.10. Fraction of labels in cycles of length at most εn. -/
noncomputable def shortCycleMass {n : ℕ} (ε : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => (cycleLength σ i : ℝ) ≤ ε * n).card : ℝ) / n

/-- Theorem 2.10. Tightness of the cycle vectors in the norm topology of ℓ¹. -/
def TightNormalizedCycles (μ : (k : ℕ) → Measure (Equiv.Perm (Fin (k + 1)))) : Prop :=
  ∀ η > (0 : ℝ), ∃ K : Set (lp (fun _ : ℕ => ℝ) 1), IsCompact K ∧
    ∀ k, 1 - η ≤ chance (μ k) {σ | normalizedCycles σ ∈ ((↑) '' K : Set (ℕ → ℝ))}

end LuceCycles
