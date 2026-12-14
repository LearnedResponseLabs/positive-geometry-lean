/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCControls
set_option backward.isDefEq.respectTransparency false
open OG OG.L1
example : ¬ IsBasis (top 2) (fPivotQ (decoded 2 [3,2,1,0]) (0 : Fin 4)) := by decide +kernel
