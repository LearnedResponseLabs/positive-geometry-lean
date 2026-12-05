import LuceCycles.TwoPaths.InitialLaw.Proofs
import LuceCycles.TwoPaths.Exposure.Proofs
import LuceCycles.TwoPaths.MarkedPaths.Proofs
import LuceCycles.TwoPaths.ExceptionalEvents.Proofs
import LuceCycles.TwoPaths.FiniteCore.Proofs
import LuceCycles.TwoPaths.Assembly.Proofs

namespace LuceCycles.TwoPaths
theorem marked_incoming_geometry : MarkedIncomingGeometry := marked_incoming_geometry_given schedule_consistency
theorem merger_needs_opportunity : MergerNeedsOpportunity := merger_needs_opportunity_given schedule_consistency
theorem jumps_le : JumpsLe := jumps_le_given schedule_consistency
theorem successes_le_incidences : SuccessesLeIncidences := successes_le_incidences_given schedule_consistency
theorem live_primary_head_count : LivePrimaryHeadCount := live_primary_head_count_given schedule_consistency
theorem ending_switch_fast_first : EndingSwitchFastFirst := ending_switch_fast_first_given schedule_consistency
theorem fast_last_prescriptions : FastLastPrescriptions := fast_last_prescriptions_given schedule_consistency
theorem ending_switch_fast_last : EndingSwitchFastLast := ending_switch_fast_last_given schedule_consistency
theorem tests_pass_of_good : TestsPassOfGood := tests_pass_of_good_given schedule_consistency
end LuceCycles.TwoPaths
