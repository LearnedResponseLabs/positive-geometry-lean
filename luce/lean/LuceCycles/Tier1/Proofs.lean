-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.Targets
import LuceCycles.Tier1.Bernoulli
import LuceCycles.Tier1.Centring
import LuceCycles.Tier1.ScaleDerivations
import LuceCycles.Tier1.Window
import LuceCycles.Tier1.Regime

namespace LuceCycles.Tier1

theorem lem_bernoulli_holds : Statements.lem_bernoulli := bernoulli_proof

theorem lem_centring_holds : Statements.lem_centring := centring_proof

theorem thm_micro_of_scale : Statements.thm_scale → Statements.thm_micro := micro_from_scale

theorem cor_window_of_scale : Statements.thm_scale → Statements.cor_window := window_from_scale

theorem cor_pd_regime_of : Statements.thm_pd → Statements.thm_micro → Statements.thm_window →
    Statements.prop_frozen → Statements.cor_pd_regime := pd_regime_from_results

theorem thm_largest_a_of_tail : Statements.thm_tail → thm_largest_a := largest_a_from_tail

end LuceCycles.Tier1
