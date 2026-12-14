/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem top_coatoms_corrected : ∀ N : ℕ, 2 ≤ N → N ≤ 4 →
    (Raw.lowerCovers (Raw.top N)).length = N := by
  intro N hlo hhi
  interval_cases N <;> decide +kernel
end OG
#print axioms OG.top_coatoms_corrected
