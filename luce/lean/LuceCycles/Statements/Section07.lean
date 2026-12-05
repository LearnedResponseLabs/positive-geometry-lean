-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Cycles

open MeasureTheory

namespace LuceCycles.Statements

/-- Lemma 7.1 (Bounded spectrum), lem:bounded-spectrum. -/
def lem_bounded_spectrum : Prop :=
  ∀ D₀ : ℝ, ∃ c > (0 : ℝ), ∀ (n : ℕ) (d : ℝ) (s : Fin n) (a : Arrangement),
    2 ≤ n → slopeRange d → span n d ≤ D₀ → c * n ≤ expectedCycle a d s

/-- Lemma 7.2 (Local bands), lem:bands. -/
def lem_bands : Prop :=
  ∃ c W₀ : ℝ, 0 < c ∧ ∀ (n : ℕ) (d : ℝ) (s : Fin n) (a : Arrangement),
    2 ≤ n → slopeRange d → W₀ ≤ width d → 20 ≤ span n d →
    ∃ labels : Finset (Fin n), c * min (n : ℝ) (width d ^ 2) ≤ (labels.card : ℝ) ∧
      ∀ t ∈ labels, c ≤ chance (permLaw n a d) {σ | t ∈ markedCycle σ s}

end LuceCycles.Statements
