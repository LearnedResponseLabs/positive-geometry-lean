/- SPDX-License-Identifier: Apache-2.0; expected proof rejection. -/
import OG.Controls
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.Control
theorem minus_complement :
    plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2) = -plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2)ᶜ := by
  rw [minus_complement_fails.1,minus_complement_fails.2]
  decide +kernel
end OG.Control
