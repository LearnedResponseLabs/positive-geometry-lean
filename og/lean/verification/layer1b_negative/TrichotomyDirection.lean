/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import Mathlib.Tactic
namespace OG
local instance {N : ℕ} (t : Matching N) (i : Fin (2*N)) : Decidable (liftable t i) := by
  unfold liftable; infer_instance
example : xing (exchange (top 2) (0 : Fin 4)) = xing (top 2) + 1 := by decide +kernel
end OG
