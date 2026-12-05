-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.Targets
import LuceCycles.Tier2.Block
import LuceCycles.Tier2.Holdback
import LuceCycles.Tier2.Final
import LuceCycles.Tier2.Switch
import LuceCycles.Tier2.Instances

namespace LuceCycles.Tier2

theorem lem_block_holds : LuceCycles.Statements.lem_block := completing_block

theorem lem_holdback_holds : LuceCycles.Statements.lem_holdback := holding_back

theorem lem_final_holds : LuceCycles.Statements.lem_final := final_matching

theorem lem_switch_holds : LuceCycles.Statements.lem_switch := exact_switch

theorem lem_block_witness : lem_block_hypotheses := block_instance

theorem lem_holdback_witness : lem_holdback_hypotheses := holdback_instance

theorem lem_final_witness : lem_final_hypotheses := final_instance

theorem lem_switch_witness : lem_switch_hypotheses := switch_instance

end LuceCycles.Tier2
