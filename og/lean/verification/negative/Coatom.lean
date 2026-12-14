/- SPDX-License-Identifier: Apache-2.0; expected proof rejection. -/
import OG.ControlDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.Control
theorem rank_one_coatom :
    (Raw.lowerCovers (Raw.top 1)).length = 1 := by decide +kernel
end OG.Control
