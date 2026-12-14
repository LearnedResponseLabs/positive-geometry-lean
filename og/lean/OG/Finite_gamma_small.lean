/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem gamma_small : Raw.gammaConnected 1 = true ∧ Raw.gammaConnected 2 = true ∧
    Raw.gammaConnected 3 = true ∧ Raw.gammaConnected 4 = true := by decide +kernel
end OG
#print axioms OG.gamma_small
