/- SPDX-License-Identifier: Apache-2.0
   Generated paths: every edge and every resolution population is kernel checked. -/
import OG.Complete2
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OG
theorem resolution_covered_2 (s t : Matching 2) (h : Resolves s t) : Relation.ReflTransGen Covers s t := by
  have ht := catalogue_complete_2 t
  have cat : Raw.matchings 2 = [[1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]] := by decide +kernel
  rw [cat] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht
  · have hrs : Raw.resolutions [1, 0, 3, 2] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [2, 3, 0, 1] = [[1, 0, 3, 2], [3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 2, 1, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
end OG
#print axioms OG.resolution_covered_2
