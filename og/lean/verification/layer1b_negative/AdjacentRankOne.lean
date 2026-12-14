/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import Mathlib.Tactic
namespace OG
local instance (i : Fin 2) : Decidable (stateB (top 1) i) := by unfold stateB; infer_instance
example : ∃ i : Fin 2, stateB (top 1) i := by decide +kernel
end OG
