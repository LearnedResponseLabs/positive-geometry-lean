-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets

namespace LuceCycles.TwoPaths

theorem wrapper_of_core : TwoPathsCore → DeadlineFibresOf →
    (Statements.lem_deadlines → Statements.lem_supply → Statements.lem_twopaths) := by
  intro core fibres deadlines supply
  rcases supply with ⟨A₂, B₁, K, C, c', p₀, hA₂, hB₁, hK, hC, hc', hp₀, clocks, hSupply⟩
  exact ⟨A₂, B₁, K, C, c', p₀, hA₂, hB₁, hK, hC, hc', hp₀, clocks, hSupply,
    core A₂ B₁ K C c' p₀ hA₂ hB₁ hK hC hc' hp₀ (fibres deadlines) clocks hSupply⟩

end LuceCycles.TwoPaths
