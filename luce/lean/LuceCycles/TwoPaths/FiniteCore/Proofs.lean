-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.Exposure.Proofs
import LuceCycles.TwoPaths.MarkedPaths.Proofs
import LuceCycles.TwoPaths.FiniteCore.Intervals
import LuceCycles.TwoPaths.FiniteCore.Merger

open MeasureTheory ProbabilityTheory

namespace LuceCycles.TwoPaths

open FiniteCoreProof

theorem live_interval_answer_bound : LiveIntervalAnswerBound := interval_answer_mass

theorem good_interval_conditional : GoodIntervalConditional := good_interval_mass

theorem good_intervals_chain : GoodIntervalsChain := good_interval_chain_mass

theorem finite_core : FiniteCore := by
  intro n W s₁ g hR hw hp hp₂ hr hf hg hu ν δ
  have hδ := interval_bound_mem hw hp hp₂
  have hsurv := good_intervals_chain W s₁ hR hw hp hp₂ hr hf hu δ hδ.1 le_rfl
  have hpow : (1 - δ) ^ goodStartCount W ≤ (1 - δ) ^ g :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hδ.2) (sub_le_self _ hδ.1) hg
  have hmerger := merger_stop_mass hR (by linarith) hp hr hf
  have hstop := first_stop_mass hR hr hf
  exact hstop.trans (add_le_add (add_le_add le_rfl hmerger) (hsurv.trans hpow))

end LuceCycles.TwoPaths
