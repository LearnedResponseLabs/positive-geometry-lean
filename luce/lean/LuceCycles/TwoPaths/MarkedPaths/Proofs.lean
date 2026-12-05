-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.MarkedPaths.Opportunities
import LuceCycles.TwoPaths.MarkedPaths.Prescriptions
import LuceCycles.TwoPaths.MarkedPaths.Counts

namespace LuceCycles.TwoPaths

open MarkedPaths

theorem head_tail_update : HeadTailUpdate := endpoint_update

theorem marked_incoming_geometry_given : ScheduleConsistency → MarkedIncomingGeometry :=
  window_mark_geometry

theorem not_same_cycle_of_closed_singleton : NotSameCycleOfClosedSingleton :=
  closed_singleton_separate

theorem closure_before_merger : ClosureBeforeMerger := closure_separates

theorem switch_half : SwitchHalf := switch_at_heads_half

theorem merger_needs_opportunity_given : ScheduleConsistency → MergerNeedsOpportunity :=
  merger_uses_both_ends

theorem jumps_le_given : ScheduleConsistency → JumpsLe := fast_first_jumps_bound

theorem successes_le_incidences_given : ScheduleConsistency → SuccessesLeIncidences :=
  singleton_success_bound

theorem live_primary_head_count_given : ScheduleConsistency → LivePrimaryHeadCount :=
  primary_head_bound

theorem ending_switch_fast_first_given : ScheduleConsistency → EndingSwitchFastFirst :=
  fast_first_interval_ends

theorem fast_last_prescriptions_given : ScheduleConsistency → FastLastPrescriptions :=
  fast_last_prescribed_slots

theorem ending_switch_fast_last_given : ScheduleConsistency → EndingSwitchFastLast :=
  fast_last_interval_ends

end LuceCycles.TwoPaths
