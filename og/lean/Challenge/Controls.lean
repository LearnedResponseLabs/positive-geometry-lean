/- SPDX-License-Identifier: Apache-2.0
   Exact negative-control witnesses frozen before their kernel proofs. -/
import OG.ControlDefs
namespace OG.Control
open Matrix
theorem all_resolutions_count : allResolutionCount 3 = 30 := by sorry
theorem minus_complement_fails :
    plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2) = 2 ∧
    plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2)ᶜ = 2 := by sorry
theorem duplicate_identity_fails :
    (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) * eta 1 (R := ℚ) *
      (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)))ᵀ) ⟨0,by decide⟩ ⟨0,by decide⟩ = 0 := by sorry
theorem glued_chart_fails :
    plucker (lift (chart star starValues)) starIndex = 1/5 ∧
    plucker (lift (literalChart star starValues)) starIndex = 1/15 := by sorry
theorem disconnected_plant : plantGamma = false := by sorry
end OG.Control
