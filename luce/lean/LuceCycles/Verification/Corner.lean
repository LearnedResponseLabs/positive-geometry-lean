import LuceCycles.Tier2.Proofs
import LuceCycles.Tier3.Proofs

namespace LuceCycles.Verification
theorem prop_corner_holds : LuceCycles.Statements.prop_corner :=
  LuceCycles.Tier3.prop_corner_of_final LuceCycles.Tier2.lem_final_holds
end LuceCycles.Verification
