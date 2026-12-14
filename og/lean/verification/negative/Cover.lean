/- SPDX-License-Identifier: Apache-2.0; expected proof rejection. -/
import OG.ControlDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.Control
theorem all_resolutions_are_covers :
    allResolutionCount 3 = 27 := by decide +kernel
end OG.Control
