/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import Mathlib.Tactic
namespace OG
example : xing (L1.decoded 3 [3,4,5,0,1,2]) - xing (L1.decoded 3 [1,0,5,4,3,2]) = 1 := by
  decide +kernel
end OG
