/- SPDX-License-Identifier: Apache-2.0; expected proof rejection. -/
import OG.Controls
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Matrix
namespace OG.Control
theorem duplicate_general_identity :
    (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) * eta 1 (R := ℚ) * (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)))ᵀ) ⟨0,by decide⟩ ⟨0,by decide⟩ = 4 := by
  rw [duplicate_identity_fails]
  decide +kernel
end OG.Control
