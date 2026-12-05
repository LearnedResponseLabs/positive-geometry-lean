-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.Targets

/-!
# Challenge: the group-1 targets

Comparison declarations; do not edit. Each `sorry` is a placeholder for the comparison tool and for
the type check in `checks/`. No solution module imports this file. The solution module
`LuceCycles.Tier1.Proofs` must declare the same names with the same types and no `sorry`.
-/

namespace LuceCycles.Tier1

/-- Lemma 3.3 (sums of independent indicators). -/
theorem lem_bernoulli_holds : Statements.lem_bernoulli := sorry

/-- Lemma 3.4 (rank centring). -/
theorem lem_centring_holds : Statements.lem_centring := sorry

/-- Theorem 2.3 from Theorem 2.1. -/
theorem thm_micro_of_scale : Statements.thm_scale → Statements.thm_micro := sorry

/-- Corollary 2.7 (D1) and (D2) from Theorem 2.1. -/
theorem cor_window_of_scale : Statements.thm_scale → Statements.cor_window := sorry

/-- Corollary 2.9 from Theorems 2.2, 2.3 and 2.8 and Proposition 11.4. -/
theorem cor_pd_regime_of : Statements.thm_pd → Statements.thm_micro → Statements.thm_window →
    Statements.prop_frozen → Statements.cor_pd_regime := sorry

/-- Theorem 2.12(a) from Theorem 2.11. -/
theorem thm_largest_a_of_tail : Statements.thm_tail → thm_largest_a := sorry

end LuceCycles.Tier1
