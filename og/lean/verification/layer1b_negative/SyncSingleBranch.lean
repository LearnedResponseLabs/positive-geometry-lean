/- SPDX-License-Identifier: Apache-2.0 -/
import OG.BCControls
set_option backward.isDefEq.respectTransparency false
open OG OG.L1
example : ¬ IsBasis (exchange (decoded 3 [5,3,4,1,2,0]) (0 : Fin 6)) {0,1,2} := by decide +kernel
