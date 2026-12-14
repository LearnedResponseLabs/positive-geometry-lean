/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OG OG.L1
example : IsBasis pRho (fPivotP pTau (5 : Fin 12)) ∨
    IsBasis pRho (fPivotP pTau (11 : Fin 12)) := by decide +kernel
