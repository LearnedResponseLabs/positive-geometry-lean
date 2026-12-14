/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem closure_tables_small :
    Raw.closuresAgree 1 = true ∧ Raw.closuresAgree 2 = true ∧
    Raw.closuresAgree 3 = true ∧ Raw.closuresAgree 4 = true := by decide +kernel
end OG
#print axioms OG.closure_tables_small
