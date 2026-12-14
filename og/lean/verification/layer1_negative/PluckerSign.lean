/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OG OG.L1
example :
    let X : Matrix (Fin 2) (Fin 4) ℤ := ![![1,1,1,1], ![1,2,3,4]]
    TP.maxMinor X {0,1} * TP.maxMinor X {2,3} +
    TP.maxMinor X {0,2} * TP.maxMinor X {1,3} +
    TP.maxMinor X {0,3} * TP.maxMinor X {1,2} = 0 := by
  change _ = (0 : ℤ)
  rw [show _ = (8 : ℤ) from OG.plucker_sign_control]
  decide +kernel
