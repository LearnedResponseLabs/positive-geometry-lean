/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem matching_counts : (matchings 1).length = 1 ∧ (matchings 2).length = 3 ∧
    (matchings 3).length = 15 ∧ (matchings 4).length = 105 := by decide +kernel
end OG
#print axioms OG.matching_counts
