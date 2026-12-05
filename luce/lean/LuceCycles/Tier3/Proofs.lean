-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.Targets
import LuceCycles.Tier3.Multiswitch
import LuceCycles.Tier3.Elementary
import LuceCycles.Tier3.Odd
import LuceCycles.Tier3.Corner
import LuceCycles.Tier3.ComparisonTails
import LuceCycles.Tier3.OddTail
import LuceCycles.Tier3.DustTightness

namespace LuceCycles.Tier3

/-- Lemma 10.3, several eligible paths. -/
theorem lem_multiswitch_holds : Statements.lem_multiswitch := multiswitch

/-- A three-head instance of Lemma 10.3 with a fixed edge and a binding deadline. -/
theorem lem_multiswitch_witness : lem_multiswitch_hypotheses := multiswitch_instance

/-- Theorem 2.12 from Theorem 2.11 and Lemmas 11.5 and 11.7. -/
theorem thm_largest_of : Statements.thm_tail → Statements.lem_lb_bounded →
    Statements.lem_lb_w2 → Statements.thm_largest := largest_from_bounds

/-- Theorem 2.1 from Lemmas 6.4, 7.1, 7.2, 8.2 and 9.1. -/
theorem thm_scale_of : Statements.lem_bounded_spectrum → Statements.lem_bands →
    Statements.lem_forward → Statements.lem_comparison → Statements.lem_fixed_width →
    Statements.thm_scale := scale_from_bounds

/-- Theorem 2.4 from Proposition 9.2. -/
theorem thm_odd_of_prop_odd : Statements.prop_odd → Statements.thm_odd := odd_from_prop

/-- Proposition 9.3 from Lemma 4.4. -/
theorem prop_corner_of_final : Statements.lem_final → Statements.prop_corner := corner_from_final

/-- Theorem 2.11 from Lemmas 8.2, 11.2 and 11.3. -/
theorem thm_tail_of : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_tail := tail_from_directional

/-- Corollary 2.6 from Theorem 2.5 and Lemmas 8.2, 11.2 and 11.3. -/
theorem cor_odd_tail_of : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_parity → Statements.cor_odd_tail := odd_tail_from_parity

/-- Proposition 9.2(b) from Lemma 8.2. -/
theorem prop_odd_b_of_comparison : Statements.lem_comparison → prop_odd_b := odd_b_from_comparison

/-- Theorem 2.10 from Lemma 10.13. -/
theorem thm_nodust_of_bound : Statements.lem_nodust_bound → Statements.thm_nodust := nodust_from_bound

end LuceCycles.Tier3
