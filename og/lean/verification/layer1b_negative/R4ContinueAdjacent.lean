/- SPDX-License-Identifier: Apache-2.0 -/
import OG.R4Controls
set_option backward.isDefEq.respectTransparency false
open OG OG.L1
example : Covers (exchange (decoded 2 [3,2,1,0]) (0 : Fin 4)) (exchange (top 2) (0 : Fin 4)) := by
  unfold Covers Resolves
  decide +kernel
