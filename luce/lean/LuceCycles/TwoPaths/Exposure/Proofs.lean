-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import LuceCycles.TwoPaths.Exposure.Trees
import LuceCycles.TwoPaths.Exposure.Queries

namespace LuceCycles.TwoPaths

theorem schedule_consistency : ScheduleConsistency := Exposure.scheduled_graphs

theorem good_intervals_order : GoodIntervalsOrder := Exposure.ordered_good_intervals

theorem window_node_law : WindowNodeLaw := Exposure.observed_node_mass

theorem window_tests_observable : WindowTestsObservable := Exposure.observed_window_tests

theorem query_uniformity : QueryUniformity := Exposure.uniform_window_queries

theorem specified_answer_bound : SpecifiedAnswerBound := Exposure.specified_answer_mass

theorem singleton_answer_bound : SingletonAnswerBound := Exposure.singleton_answer_mass

theorem avoidance_bound : AvoidanceBound := Exposure.avoidance_answer_mass

theorem padded_lower_bound : PaddedLowerBound := Exposure.padded_mass

theorem conditional_chain : ConditionalChain := Exposure.chained_mass

theorem opportunity_sum : OpportunitySum := Exposure.summed_opportunities

theorem first_stop_partition : FirstStopPartition := Exposure.partition_mass

end LuceCycles.TwoPaths
