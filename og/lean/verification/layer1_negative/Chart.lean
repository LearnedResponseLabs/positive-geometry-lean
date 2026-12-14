/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Controls
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OG OG.L1
example :
    let s := decoded 3 [5,4,3,2,1,0]
    let t := decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![1,1,1,1,1,1], ![1,2,3,4,5,6], ![1,4,9,16,25,36]]
    TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) =
    TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) := by
  dsimp only
  have h := OG.bc_chart_unconstrained_control
  dsimp only at h
  rw [h.2.2.2.1,h.2.2.2.2]
  decide +kernel
