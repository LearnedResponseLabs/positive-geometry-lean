-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Targets

/-!
# Challenge: the third round's targets

Comparison declarations; do not edit. Each `sorry` is a placeholder for the comparison tool and for the type check.
No solution module imports this file. The solution module `LuceCycles.Tier3.Proofs` must declare
the same names with the same types and no `sorry`. A derivation `A → B` proves the paper's step
from the Lean statements of the results it cites; it does not prove those results.
-/

namespace LuceCycles.Tier3

/-- Lemma 10.3 (several eligible paths). -/
theorem lem_multiswitch_holds : Statements.lem_multiswitch := sorry

/-- Lemma 10.3's hypotheses can hold, with three heads, a fixed edge and binding deadlines. -/
theorem lem_multiswitch_witness : lem_multiswitch_hypotheses := sorry

/-- Theorem 2.12 from Theorem 2.11 and Lemmas 11.5 and 11.7. -/
theorem thm_largest_of : Statements.thm_tail → Statements.lem_lb_bounded →
    Statements.lem_lb_w2 → Statements.thm_largest := sorry

/-- Theorem 2.1 from Lemmas 6.4, 7.1, 7.2, 8.2 and 9.1. -/
theorem thm_scale_of : Statements.lem_bounded_spectrum → Statements.lem_bands →
    Statements.lem_forward → Statements.lem_comparison → Statements.lem_fixed_width →
    Statements.thm_scale := sorry

/-- Theorem 2.4 from Proposition 9.2. -/
theorem thm_odd_of_prop_odd : Statements.prop_odd → Statements.thm_odd := sorry

/-- Proposition 9.3 from Lemma 4.4. -/
theorem prop_corner_of_final : Statements.lem_final → Statements.prop_corner := sorry

/-- Theorem 2.11 from Lemmas 8.2, 11.2 and 11.3. -/
theorem thm_tail_of : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_tail := sorry

/-- Corollary 2.6 from Theorem 2.5 and Lemmas 8.2, 11.2 and 11.3. -/
theorem cor_odd_tail_of : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_parity → Statements.cor_odd_tail := sorry

/-- Proposition 9.2(b) from Lemma 8.2. -/
theorem prop_odd_b_of_comparison : Statements.lem_comparison → prop_odd_b := sorry

/-- Theorem 2.10 from Lemma 10.13. -/
theorem thm_nodust_of_bound : Statements.lem_nodust_bound → Statements.thm_nodust := sorry

end LuceCycles.Tier3
