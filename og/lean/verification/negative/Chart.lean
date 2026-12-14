/- SPDX-License-Identifier: Apache-2.0; expected proof rejection. -/
import OG.Controls
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.Control
theorem literal_glued_chart :
    plucker (lift (literalChart star starValues)) starIndex = plucker (lift (chart star starValues)) starIndex := by
  rw [glued_chart_fails.1,glued_chart_fails.2]
  norm_num
  decide +kernel
end OG.Control
