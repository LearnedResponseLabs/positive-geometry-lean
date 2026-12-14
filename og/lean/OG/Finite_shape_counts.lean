/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem shape_counts : Raw.trivialShapeCount 1 = 1 ∧ Raw.trivialShapeCount 2 = 2 ∧
    Raw.trivialShapeCount 3 = 8 ∧ Raw.trivialShapeCount 4 = 52 := by decide +kernel
end OG
#print axioms OG.shape_counts
