/- SPDX-License-Identifier: Apache-2.0 -/
import OG.PluckerThree
set_option backward.isDefEq.respectTransparency false
namespace OG
example :
    let X : Matrix (Fin 3) (Fin 5) ℤ :=
      ![![1,1,1,1,1], ![1,2,3,4,5], ![1,4,9,16,25]]
    TP.maxMinor X {0,2,3} * TP.maxMinor X {1,2,4} -
      TP.maxMinor X {0,1,2} * TP.maxMinor X {2,3,4} +
      TP.maxMinor X {0,2,4} * TP.maxMinor X {1,2,3} = 0 := by
  dsimp
  rw [L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide),
    L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide),
    L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide)]
  decide
end OG
