/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComponentControls
namespace OG
example : L1.CrossingReach (exchange (top 2) (0 : Fin 4)) 0 1 := by
  rw [L1.lower_two_reach]
  decide +kernel
end OG
