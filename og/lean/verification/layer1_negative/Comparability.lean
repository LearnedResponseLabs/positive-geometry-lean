/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OG OG.L1
example : ¬ IsBasis (decoded 3 [3,5,4,0,2,1])
    (fPivotQ (decoded 3 [5,4,3,2,1,0]) (1 : Fin 6)) := by decide +kernel
