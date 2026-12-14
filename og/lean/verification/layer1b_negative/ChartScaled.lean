/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCControls
open OG OG.L1
example :
    let s := decoded 3 [5,4,3,2,1,0]
    let t := decoded 3 [5,3,4,1,2,0]
    let X : Matrix (Fin 3) (Fin 6) ℤ :=
      ![![2,1,1,1,1,1], ![2,2,3,4,5,6], ![2,4,9,16,25,36]]
    TP.maxMinor X (fPivotQ t (0 : Fin 6)) * TP.maxMinor X (fPivotP s (0 : Fin 6)) =
      TP.maxMinor X (fPivotP t (0 : Fin 6)) * TP.maxMinor X (fPivotQ s (0 : Fin 6)) := by
  dsimp only
  have h := bc_chart_scaled_control
  dsimp only at h
  rw [h.2.2.2.1,h.2.2.2.2]
  decide +kernel
