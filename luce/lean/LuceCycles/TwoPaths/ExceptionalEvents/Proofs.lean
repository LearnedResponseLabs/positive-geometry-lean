-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.ExceptionalEvents.GoodStarts
import LuceCycles.TwoPaths.ExceptionalEvents.Tests

namespace LuceCycles.TwoPaths

theorem schedule_guard_of_supply : ScheduleGuardOfSupply := secondary_schedule_pass

theorem tests_pass_of_good_given : ScheduleConsistency → TestsPassOfGood := good_excludes_first_failure

theorem good_starts_markov : GoodStartsMarkov := good_start_count_bound

end LuceCycles.TwoPaths
