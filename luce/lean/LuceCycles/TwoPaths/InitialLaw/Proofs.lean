-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.InitialLaw.DeadlineBridge
import LuceCycles.TwoPaths.InitialLaw.FibreSum
import LuceCycles.TwoPaths.InitialLaw.Asymptotics

namespace LuceCycles.TwoPaths

theorem deadline_fibres_of : DeadlineFibresOf := InitialLaw.average_deadline_law

theorem chance_eq_sum_fibres : ChanceEqSumFibres := InitialLaw.sum_over_allotments

theorem two_paths_asymptotics : TwoPathsAsymptotics := InitialLaw.critical_window_estimates

end LuceCycles.TwoPaths
