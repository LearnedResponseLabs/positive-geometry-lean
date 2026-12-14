/- SPDX-License-Identifier: Apache-2.0
   Generated paths: every edge and every resolution population is kernel checked. -/
import OG.Complete3
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OG
theorem resolution_covered_3 (s t : Matching 3) (h : Resolves s t) : Relation.ReflTransGen Covers s t := by
  have ht := catalogue_complete_3 t
  have cat : Raw.matchings 3 = [[1, 0, 3, 2, 5, 4], [1, 0, 4, 5, 2, 3], [1, 0, 5, 4, 3, 2], [2, 3, 0, 1, 5, 4], [2, 4, 0, 5, 1, 3], [2, 5, 0, 4, 3, 1], [3, 2, 1, 0, 5, 4], [3, 4, 5, 0, 1, 2], [3, 5, 4, 0, 2, 1], [4, 2, 1, 5, 0, 3], [4, 3, 5, 1, 0, 2], [4, 5, 3, 2, 0, 1], [5, 2, 1, 4, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 3, 2, 1, 0]] := by decide +kernel
  rw [cat] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · have hrs : Raw.resolutions [1, 0, 3, 2, 5, 4] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [1, 0, 4, 5, 2, 3] = [[1, 0, 3, 2, 5, 4], [1, 0, 5, 4, 3, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 5, 4, 3, 2] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [2, 3, 0, 1, 5, 4] = [[1, 0, 3, 2, 5, 4], [3, 2, 1, 0, 5, 4]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 4, 0, 5, 1, 3] = [[1, 0, 4, 5, 2, 3], [4, 2, 1, 5, 0, 3], [2, 3, 0, 1, 5, 4], [2, 5, 0, 4, 3, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 5, 0, 4, 3, 1] = [[1, 0, 5, 4, 3, 2], [5, 2, 1, 4, 3, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 2, 1, 0, 5, 4] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [3, 4, 5, 0, 1, 2] = [[1, 0, 5, 4, 3, 2], [4, 3, 5, 1, 0, 2], [2, 4, 0, 5, 1, 3], [5, 4, 3, 2, 1, 0], [3, 2, 1, 0, 5, 4], [3, 5, 4, 0, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2] := hs
      let mid0 : Matching 3 := (fromList 3 [1, 0, 4, 5, 2, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 5, 2, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 3 := (fromList 3 [2, 4, 0, 5, 1, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 5, 1, 3] := by
        dsimp [mid1]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 t := by
        unfold Covers Resolves xing
        rw [hm1, ht]
        decide +kernel
      exact (((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2))
    · have hstart : s.encode = [4, 3, 5, 1, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 5, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0] := hs
      let mid0 : Matching 3 := (fromList 3 [4, 5, 3, 2, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 5, 3, 2, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 3 := (fromList 3 [3, 5, 4, 0, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 4, 0, 2, 1] := by
        dsimp [mid1]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 t := by
        unfold Covers Resolves xing
        rw [hm1, ht]
        decide +kernel
      exact (((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2))
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4] := hs
      let mid0 : Matching 3 := (fromList 3 [2, 3, 0, 1, 5, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 5, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 3 := (fromList 3 [2, 4, 0, 5, 1, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 5, 1, 3] := by
        dsimp [mid1]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 t := by
        unfold Covers Resolves xing
        rw [hm1, ht]
        decide +kernel
      exact (((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2))
    · have hstart : s.encode = [3, 5, 4, 0, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 5, 4, 0, 2, 1] = [[1, 0, 4, 5, 2, 3], [5, 3, 4, 1, 2, 0], [2, 5, 0, 4, 3, 1], [4, 5, 3, 2, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 2, 1, 5, 0, 3] = [[3, 2, 1, 0, 5, 4], [5, 2, 1, 4, 3, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 3, 5, 1, 0, 2] = [[2, 3, 0, 1, 5, 4], [5, 3, 4, 1, 2, 0], [4, 2, 1, 5, 0, 3], [4, 5, 3, 2, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 5, 3, 2, 0, 1] = [[1, 0, 3, 2, 5, 4], [5, 4, 3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 2, 1, 4, 3, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [5, 3, 4, 1, 2, 0] = [[5, 2, 1, 4, 3, 0], [5, 4, 3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 4, 3, 2, 1, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
end OG
#print axioms OG.resolution_covered_3
