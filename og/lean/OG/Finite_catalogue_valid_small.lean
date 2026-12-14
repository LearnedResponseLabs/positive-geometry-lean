/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Defs
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG
theorem catalogue_valid_small : Raw.catalogueValid 1 = true ∧ Raw.catalogueValid 2 = true ∧
    Raw.catalogueValid 3 = true ∧ Raw.catalogueValid 4 = true := by decide +kernel
end OG
#print axioms OG.catalogue_valid_small
