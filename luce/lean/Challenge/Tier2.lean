-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Targets

/-!
# Challenge: the group-2 targets

Comparison declarations; do not edit. Each `sorry` is a placeholder for the comparison tool and for
the type check in `checks/`. No solution module imports this file. The solution module
`LuceCycles.Tier2.Proofs` must declare the same names with the same types and no `sorry`.
-/

namespace LuceCycles.Tier2

/-- Lemma 4.2 (completing a block with external paths). -/
theorem lem_block_holds : Statements.lem_block := sorry

/-- Lemma 4.3 (holding back slots). -/
theorem lem_holdback_holds : Statements.lem_holdback := sorry

/-- Lemma 4.4 (the final matching). -/
theorem lem_final_holds : Statements.lem_final := sorry

/-- Lemma 10.2 (the exact switch). -/
theorem lem_switch_holds : Statements.lem_switch := sorry

/-- Lemma 4.2's hypotheses can hold, with its bounds below one. -/
theorem lem_block_witness : lem_block_hypotheses := sorry

/-- Lemma 4.3's hypotheses can hold, with its bound below one. -/
theorem lem_holdback_witness : lem_holdback_hypotheses := sorry

/-- Lemma 4.4's hypotheses can hold for a law that is not uniform. -/
theorem lem_final_witness : lem_final_hypotheses := sorry

/-- Lemma 10.2's hypotheses can hold, with a fixed edge and binding deadlines. -/
theorem lem_switch_witness : lem_switch_hypotheses := sorry

end LuceCycles.Tier2
