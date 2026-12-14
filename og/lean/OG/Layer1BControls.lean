/- SPDX-License-Identifier: Apache-2.0 -/
import OG.PluckerThree
set_option backward.isDefEq.respectTransparency false
namespace OG
/-- Dropping pairSign with unsorted distinguished columns gives 64, not zero. -/
theorem sorted_sign_control :
    let X : Matrix (Fin 3) (Fin 5) ℤ :=
      ![![1,1,1,1,1], ![1,2,3,4,5], ![1,4,9,16,25]]
    TP.maxMinor X {0,2,3} * TP.maxMinor X {1,2,4} -
      TP.maxMinor X {0,1,2} * TP.maxMinor X {2,3,4} +
      TP.maxMinor X {0,2,4} * TP.maxMinor X {1,2,3} = 64 := by
  dsimp
  rw [L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide),
    L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide),
    L1.triple_minor _ (by decide) (by decide), L1.triple_minor _ (by decide) (by decide)]
  decide
end OG
#print axioms OG.sorted_sign_control

namespace OG
/-- A spectator joining the two opposite open arcs makes the drop three. -/
theorem resolution_spectator_control :
    xing (L1.decoded 3 [3,4,5,0,1,2]) - xing (L1.decoded 3 [1,0,5,4,3,2]) = 3 := by
  decide +kernel
end OG
#print axioms OG.resolution_spectator_control

namespace OG
local instance layer1bDecidableLiftable {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (liftable t i) := by
  unfold liftable; infer_instance

theorem trichotomy_direction_control :
    xing (exchange (top 2) (0 : Fin 4)) = 0 ∧ xing (top 2) = 1 := by decide +kernel

theorem liftable_top_control : ∀ i : Fin 4, ¬ liftable (top 2) i := by decide +kernel

theorem A_empty_nontop_control : liftable (L1.decoded 2 [1,0,3,2]) (1 : Fin 4) := by decide +kernel
end OG
