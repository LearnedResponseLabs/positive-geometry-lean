/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverLifting
set_option backward.isDefEq.respectTransparency false
namespace OG
open L1
/-- Once adjacent, a lower lift can lower the upper matching instead. -/
theorem r4_stop_control :
    let s := decoded 2 [3,2,1,0]
    Covers s (top 2) ∧ Adjacent s (top 2) ∧ liftable s (0 : Fin 4) ∧
      ¬ liftable (top 2) (0 : Fin 4) ∧
      ¬ Covers (exchange s (0 : Fin 4)) (exchange (top 2) (0 : Fin 4)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Covers Resolves; decide +kernel
  · exact ⟨0,by unfold liftable; decide +kernel,by apply L1.matching_eq; decide +kernel⟩
  · unfold liftable; decide +kernel
  · unfold liftable; decide +kernel
  · unfold Covers Resolves; decide +kernel
end OG
#print axioms OG.r4_stop_control
