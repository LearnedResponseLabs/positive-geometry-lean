/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem top_coatoms_one : (Raw.lowerCovers (Raw.top 1)).length = 0 := by decide +kernel
end OG
#print axioms OG.top_coatoms_one
