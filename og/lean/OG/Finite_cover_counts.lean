/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem cover_counts : Raw.coverCount 1 = 0 ∧ Raw.coverCount 2 = 2 ∧
    Raw.coverCount 3 = 27 ∧ Raw.coverCount 4 = 344 := by decide +kernel
end OG
#print axioms OG.cover_counts
