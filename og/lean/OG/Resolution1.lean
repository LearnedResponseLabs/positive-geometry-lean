/- SPDX-License-Identifier: Apache-2.0
   Generated paths: every edge and every resolution population is kernel checked. -/
import OG.Complete1
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OG
theorem resolution_covered_1 (s t : Matching 1) (h : Resolves s t) : Relation.ReflTransGen Covers s t := by
  have ht := catalogue_complete_1 t
  have cat : Raw.matchings 1 = [[1, 0]] := by decide +kernel
  rw [cat] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have hrs : Raw.resolutions [1, 0] = [] := by decide +kernel
  change s.encode ∈ Raw.resolutions t.encode at h
  rw [ht, hrs] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
end OG
#print axioms OG.resolution_covered_1
