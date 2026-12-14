/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import Mathlib.Tactic
namespace OG
local instance {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (liftable t i) := by
  unfold liftable; infer_instance
example : ∀ i : Fin 4, ¬ liftable (L1.decoded 2 [1,0,3,2]) i := by decide +kernel
end OG
