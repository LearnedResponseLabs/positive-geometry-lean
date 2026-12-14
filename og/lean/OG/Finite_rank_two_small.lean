/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem rank_two_small :
    (Raw.rankTwo 1).isEmpty = true ∧ (Raw.rankTwo 2).isEmpty = true ∧
    (Raw.rankTwo 3).length = 18 ∧ (Raw.rankTwo 3).all (· == 2) = true ∧
    (Raw.rankTwo 4).length = 502 ∧ (Raw.rankTwo 4).all (· == 2) = true := by decide +kernel
end OG
#print axioms OG.rank_two_small
