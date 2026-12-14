/- SPDX-License-Identifier: Apache-2.0
   Generated paths: every edge and every resolution population is kernel checked. -/
import OG.Complete4
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace OG
theorem resolution_covered_4 (s t : Matching 4) (h : Resolves s t) : Relation.ReflTransGen Covers s t := by
  have ht := catalogue_complete_4 t
  have cat : Raw.matchings 4 = [[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 3, 2, 6, 7, 4, 5], [1, 0, 3, 2, 7, 6, 5, 4], [1, 0, 4, 5, 2, 3, 7, 6], [1, 0, 4, 6, 2, 7, 3, 5], [1, 0, 4, 7, 2, 6, 5, 3], [1, 0, 5, 4, 3, 2, 7, 6], [1, 0, 5, 6, 7, 2, 3, 4], [1, 0, 5, 7, 6, 2, 4, 3], [1, 0, 6, 4, 3, 7, 2, 5], [1, 0, 6, 5, 7, 3, 2, 4], [1, 0, 6, 7, 5, 4, 2, 3], [1, 0, 7, 4, 3, 6, 5, 2], [1, 0, 7, 5, 6, 3, 4, 2], [1, 0, 7, 6, 5, 4, 3, 2], [2, 3, 0, 1, 5, 4, 7, 6], [2, 3, 0, 1, 6, 7, 4, 5], [2, 3, 0, 1, 7, 6, 5, 4], [2, 4, 0, 5, 1, 3, 7, 6], [2, 4, 0, 6, 1, 7, 3, 5], [2, 4, 0, 7, 1, 6, 5, 3], [2, 5, 0, 4, 3, 1, 7, 6], [2, 5, 0, 6, 7, 1, 3, 4], [2, 5, 0, 7, 6, 1, 4, 3], [2, 6, 0, 4, 3, 7, 1, 5], [2, 6, 0, 5, 7, 3, 1, 4], [2, 6, 0, 7, 5, 4, 1, 3], [2, 7, 0, 4, 3, 6, 5, 1], [2, 7, 0, 5, 6, 3, 4, 1], [2, 7, 0, 6, 5, 4, 3, 1], [3, 2, 1, 0, 5, 4, 7, 6], [3, 2, 1, 0, 6, 7, 4, 5], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 0, 1, 2, 7, 6], [3, 4, 6, 0, 1, 7, 2, 5], [3, 4, 7, 0, 1, 6, 5, 2], [3, 5, 4, 0, 2, 1, 7, 6], [3, 5, 6, 0, 7, 1, 2, 4], [3, 5, 7, 0, 6, 1, 4, 2], [3, 6, 4, 0, 2, 7, 1, 5], [3, 6, 5, 0, 7, 2, 1, 4], [3, 6, 7, 0, 5, 4, 1, 2], [3, 7, 4, 0, 2, 6, 5, 1], [3, 7, 5, 0, 6, 2, 4, 1], [3, 7, 6, 0, 5, 4, 2, 1], [4, 2, 1, 5, 0, 3, 7, 6], [4, 2, 1, 6, 0, 7, 3, 5], [4, 2, 1, 7, 0, 6, 5, 3], [4, 3, 5, 1, 0, 2, 7, 6], [4, 3, 6, 1, 0, 7, 2, 5], [4, 3, 7, 1, 0, 6, 5, 2], [4, 5, 3, 2, 0, 1, 7, 6], [4, 5, 6, 7, 0, 1, 2, 3], [4, 5, 7, 6, 0, 1, 3, 2], [4, 6, 3, 2, 0, 7, 1, 5], [4, 6, 5, 7, 0, 2, 1, 3], [4, 6, 7, 5, 0, 3, 1, 2], [4, 7, 3, 2, 0, 6, 5, 1], [4, 7, 5, 6, 0, 2, 3, 1], [4, 7, 6, 5, 0, 3, 2, 1], [5, 2, 1, 4, 3, 0, 7, 6], [5, 2, 1, 6, 7, 0, 3, 4], [5, 2, 1, 7, 6, 0, 4, 3], [5, 3, 4, 1, 2, 0, 7, 6], [5, 3, 6, 1, 7, 0, 2, 4], [5, 3, 7, 1, 6, 0, 4, 2], [5, 4, 3, 2, 1, 0, 7, 6], [5, 4, 6, 7, 1, 0, 2, 3], [5, 4, 7, 6, 1, 0, 3, 2], [5, 6, 3, 2, 7, 0, 1, 4], [5, 6, 4, 7, 2, 0, 1, 3], [5, 6, 7, 4, 3, 0, 1, 2], [5, 7, 3, 2, 6, 0, 4, 1], [5, 7, 4, 6, 2, 0, 3, 1], [5, 7, 6, 4, 3, 0, 2, 1], [6, 2, 1, 4, 3, 7, 0, 5], [6, 2, 1, 5, 7, 3, 0, 4], [6, 2, 1, 7, 5, 4, 0, 3], [6, 3, 4, 1, 2, 7, 0, 5], [6, 3, 5, 1, 7, 2, 0, 4], [6, 3, 7, 1, 5, 4, 0, 2], [6, 4, 3, 2, 1, 7, 0, 5], [6, 4, 5, 7, 1, 2, 0, 3], [6, 4, 7, 5, 1, 3, 0, 2], [6, 5, 3, 2, 7, 1, 0, 4], [6, 5, 4, 7, 2, 1, 0, 3], [6, 5, 7, 4, 3, 1, 0, 2], [6, 7, 3, 2, 5, 4, 0, 1], [6, 7, 4, 5, 2, 3, 0, 1], [6, 7, 5, 4, 3, 2, 0, 1], [7, 2, 1, 4, 3, 6, 5, 0], [7, 2, 1, 5, 6, 3, 4, 0], [7, 2, 1, 6, 5, 4, 3, 0], [7, 3, 4, 1, 2, 6, 5, 0], [7, 3, 5, 1, 6, 2, 4, 0], [7, 3, 6, 1, 5, 4, 2, 0], [7, 4, 3, 2, 1, 6, 5, 0], [7, 4, 5, 6, 1, 2, 3, 0], [7, 4, 6, 5, 1, 3, 2, 0], [7, 5, 3, 2, 6, 1, 4, 0], [7, 5, 4, 6, 2, 1, 3, 0], [7, 5, 6, 4, 3, 1, 2, 0], [7, 6, 3, 2, 5, 4, 1, 0], [7, 6, 4, 5, 2, 3, 1, 0], [7, 6, 5, 4, 3, 2, 1, 0]] := by decide +kernel
  rw [cat] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · have hrs : Raw.resolutions [1, 0, 3, 2, 5, 4, 7, 6] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [1, 0, 3, 2, 6, 7, 4, 5] = [[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 3, 2, 7, 6, 5, 4]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 3, 2, 7, 6, 5, 4] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [1, 0, 4, 5, 2, 3, 7, 6] = [[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 5, 4, 3, 2, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 4, 6, 2, 7, 3, 5] = [[1, 0, 3, 2, 6, 7, 4, 5], [1, 0, 6, 4, 3, 7, 2, 5], [1, 0, 4, 5, 2, 3, 7, 6], [1, 0, 4, 7, 2, 6, 5, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 6, 4, 3, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 4, 7, 2, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 4, 7, 2, 6, 5, 3] = [[1, 0, 3, 2, 7, 6, 5, 4], [1, 0, 7, 4, 3, 6, 5, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 5, 4, 3, 2, 7, 6] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [1, 0, 5, 6, 7, 2, 3, 4] = [[1, 0, 3, 2, 7, 6, 5, 4], [1, 0, 6, 5, 7, 3, 2, 4], [1, 0, 4, 6, 2, 7, 3, 5], [1, 0, 7, 6, 5, 4, 3, 2], [1, 0, 5, 4, 3, 2, 7, 6], [1, 0, 5, 7, 6, 2, 4, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 3, 2, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 3, 2, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [1, 0, 4, 6, 2, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [1, 0, 4, 6, 2, 7, 3, 5] := by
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
    · have hstart : s.encode = [1, 0, 6, 5, 7, 3, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 4, 6, 2, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 6, 7, 5, 4, 2, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 6, 7, 5, 4, 2, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [1, 0, 5, 7, 6, 2, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [1, 0, 5, 7, 6, 2, 4, 3] := by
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
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 4, 5, 2, 3, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 5, 2, 3, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [1, 0, 4, 6, 2, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [1, 0, 4, 6, 2, 7, 3, 5] := by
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
    · have hstart : s.encode = [1, 0, 5, 7, 6, 2, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 5, 7, 6, 2, 4, 3] = [[1, 0, 3, 2, 6, 7, 4, 5], [1, 0, 7, 5, 6, 3, 4, 2], [1, 0, 4, 7, 2, 6, 5, 3], [1, 0, 6, 7, 5, 4, 2, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 5, 6, 3, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 4, 7, 2, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 6, 7, 5, 4, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 6, 4, 3, 7, 2, 5] = [[1, 0, 5, 4, 3, 2, 7, 6], [1, 0, 7, 4, 3, 6, 5, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 6, 5, 7, 3, 2, 4] = [[1, 0, 4, 5, 2, 3, 7, 6], [1, 0, 7, 5, 6, 3, 4, 2], [1, 0, 6, 4, 3, 7, 2, 5], [1, 0, 6, 7, 5, 4, 2, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 5, 6, 3, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 6, 4, 3, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 6, 7, 5, 4, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 6, 7, 5, 4, 2, 3] = [[1, 0, 3, 2, 5, 4, 7, 6], [1, 0, 7, 6, 5, 4, 3, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 7, 4, 3, 6, 5, 2] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [1, 0, 7, 5, 6, 3, 4, 2] = [[1, 0, 7, 4, 3, 6, 5, 2], [1, 0, 7, 6, 5, 4, 3, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [1, 0, 7, 6, 5, 4, 3, 2] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [2, 3, 0, 1, 5, 4, 7, 6] = [[1, 0, 3, 2, 5, 4, 7, 6], [3, 2, 1, 0, 5, 4, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 3, 0, 1, 6, 7, 4, 5] = [[1, 0, 3, 2, 6, 7, 4, 5], [3, 2, 1, 0, 6, 7, 4, 5], [2, 3, 0, 1, 5, 4, 7, 6], [2, 3, 0, 1, 7, 6, 5, 4]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 3, 0, 1, 7, 6, 5, 4] = [[1, 0, 3, 2, 7, 6, 5, 4], [3, 2, 1, 0, 7, 6, 5, 4]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 4, 0, 5, 1, 3, 7, 6] = [[1, 0, 4, 5, 2, 3, 7, 6], [4, 2, 1, 5, 0, 3, 7, 6], [2, 3, 0, 1, 5, 4, 7, 6], [2, 5, 0, 4, 3, 1, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 4, 0, 6, 1, 7, 3, 5] = [[1, 0, 4, 6, 2, 7, 3, 5], [4, 2, 1, 6, 0, 7, 3, 5], [2, 3, 0, 1, 6, 7, 4, 5], [2, 6, 0, 4, 3, 7, 1, 5], [2, 4, 0, 5, 1, 3, 7, 6], [2, 4, 0, 7, 1, 6, 5, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 6, 2, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 6, 0, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 4, 3, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 5, 1, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 7, 1, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 4, 0, 7, 1, 6, 5, 3] = [[1, 0, 4, 7, 2, 6, 5, 3], [4, 2, 1, 7, 0, 6, 5, 3], [2, 3, 0, 1, 7, 6, 5, 4], [2, 7, 0, 4, 3, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 7, 2, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 7, 0, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 4, 3, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 5, 0, 4, 3, 1, 7, 6] = [[1, 0, 5, 4, 3, 2, 7, 6], [5, 2, 1, 4, 3, 0, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 5, 0, 6, 7, 1, 3, 4] = [[1, 0, 5, 6, 7, 2, 3, 4], [5, 2, 1, 6, 7, 0, 3, 4], [2, 3, 0, 1, 7, 6, 5, 4], [2, 6, 0, 5, 7, 3, 1, 4], [2, 4, 0, 6, 1, 7, 3, 5], [2, 7, 0, 6, 5, 4, 3, 1], [2, 5, 0, 4, 3, 1, 7, 6], [2, 5, 0, 7, 6, 1, 4, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 6, 7, 2, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 6, 7, 0, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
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
    · have hstart : s.encode = [2, 6, 0, 5, 7, 3, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 6, 1, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 6, 5, 4, 3, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 6, 0, 7, 5, 4, 1, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 6, 0, 7, 5, 4, 1, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 5, 0, 7, 6, 1, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 5, 0, 7, 6, 1, 4, 3] := by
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
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 4, 0, 5, 1, 3, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 4, 0, 5, 1, 3, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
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
    · have hstart : s.encode = [2, 5, 0, 7, 6, 1, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 5, 0, 7, 6, 1, 4, 3] = [[1, 0, 5, 7, 6, 2, 4, 3], [5, 2, 1, 7, 6, 0, 4, 3], [2, 3, 0, 1, 6, 7, 4, 5], [2, 7, 0, 5, 6, 3, 4, 1], [2, 4, 0, 7, 1, 6, 5, 3], [2, 6, 0, 7, 5, 4, 1, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 7, 6, 2, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 7, 6, 0, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 5, 6, 3, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 7, 1, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 7, 5, 4, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 6, 0, 4, 3, 7, 1, 5] = [[1, 0, 6, 4, 3, 7, 2, 5], [6, 2, 1, 4, 3, 7, 0, 5], [2, 5, 0, 4, 3, 1, 7, 6], [2, 7, 0, 4, 3, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 4, 3, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 4, 3, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 4, 3, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 6, 0, 5, 7, 3, 1, 4] = [[1, 0, 6, 5, 7, 3, 2, 4], [6, 2, 1, 5, 7, 3, 0, 4], [2, 4, 0, 5, 1, 3, 7, 6], [2, 7, 0, 5, 6, 3, 4, 1], [2, 6, 0, 4, 3, 7, 1, 5], [2, 6, 0, 7, 5, 4, 1, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 5, 7, 3, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 5, 7, 3, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 5, 1, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 5, 6, 3, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 4, 3, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 7, 5, 4, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 6, 0, 7, 5, 4, 1, 3] = [[1, 0, 6, 7, 5, 4, 2, 3], [6, 2, 1, 7, 5, 4, 0, 3], [2, 3, 0, 1, 5, 4, 7, 6], [2, 7, 0, 6, 5, 4, 3, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 7, 5, 4, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 7, 5, 4, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 6, 5, 4, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 7, 0, 4, 3, 6, 5, 1] = [[1, 0, 7, 4, 3, 6, 5, 2], [7, 2, 1, 4, 3, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 7, 0, 5, 6, 3, 4, 1] = [[1, 0, 7, 5, 6, 3, 4, 2], [7, 2, 1, 5, 6, 3, 4, 0], [2, 7, 0, 4, 3, 6, 5, 1], [2, 7, 0, 6, 5, 4, 3, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 5, 6, 3, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 5, 6, 3, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 4, 3, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 6, 5, 4, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [2, 7, 0, 6, 5, 4, 3, 1] = [[1, 0, 7, 6, 5, 4, 3, 2], [7, 2, 1, 6, 5, 4, 3, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 2, 1, 0, 5, 4, 7, 6] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [3, 2, 1, 0, 6, 7, 4, 5] = [[3, 2, 1, 0, 5, 4, 7, 6], [3, 2, 1, 0, 7, 6, 5, 4]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 2, 1, 0, 7, 6, 5, 4] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [3, 4, 5, 0, 1, 2, 7, 6] = [[1, 0, 5, 4, 3, 2, 7, 6], [4, 3, 5, 1, 0, 2, 7, 6], [2, 4, 0, 5, 1, 3, 7, 6], [5, 4, 3, 2, 1, 0, 7, 6], [3, 2, 1, 0, 5, 4, 7, 6], [3, 5, 4, 0, 2, 1, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 4, 5, 2, 3, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 5, 2, 3, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 5, 1, 3, 7, 6]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 5, 1, 3, 7, 6] := by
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
    · have hstart : s.encode = [4, 3, 5, 1, 0, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 5, 1, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 5, 3, 2, 0, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 5, 3, 2, 0, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 4, 0, 2, 1, 7, 6]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 4, 0, 2, 1, 7, 6] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 5, 4, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 5, 4, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 5, 1, 3, 7, 6]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 5, 1, 3, 7, 6] := by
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
    · have hstart : s.encode = [3, 5, 4, 0, 2, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 4, 6, 0, 1, 7, 2, 5] = [[1, 0, 6, 4, 3, 7, 2, 5], [4, 3, 6, 1, 0, 7, 2, 5], [2, 4, 0, 6, 1, 7, 3, 5], [6, 4, 3, 2, 1, 7, 0, 5], [3, 2, 1, 0, 6, 7, 4, 5], [3, 6, 4, 0, 2, 7, 1, 5], [3, 4, 5, 0, 1, 2, 7, 6], [3, 4, 7, 0, 1, 6, 5, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 4, 3, 7, 2, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 4, 6, 2, 7, 3, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 6, 2, 7, 3, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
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
    · have hstart : s.encode = [4, 3, 6, 1, 0, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 6, 1, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 4, 3, 2, 1, 7, 0, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 6, 3, 2, 0, 7, 1, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 6, 3, 2, 0, 7, 1, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 4, 0, 2, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 4, 0, 2, 7, 1, 5] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 6, 7, 4, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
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
    · have hstart : s.encode = [3, 6, 4, 0, 2, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 5, 0, 1, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 7, 0, 1, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 4, 7, 0, 1, 6, 5, 2] = [[1, 0, 7, 4, 3, 6, 5, 2], [4, 3, 7, 1, 0, 6, 5, 2], [2, 4, 0, 7, 1, 6, 5, 3], [7, 4, 3, 2, 1, 6, 5, 0], [3, 2, 1, 0, 7, 6, 5, 4], [3, 7, 4, 0, 2, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 4, 7, 2, 6, 5, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 7, 2, 6, 5, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 7, 1, 6, 5, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 7, 1, 6, 5, 3] := by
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
    · have hstart : s.encode = [4, 3, 7, 1, 0, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 4, 0, 7, 1, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 7, 3, 2, 0, 6, 5, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 7, 3, 2, 0, 6, 5, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 7, 4, 0, 2, 6, 5, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 7, 4, 0, 2, 6, 5, 1] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 7, 6, 5, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 7, 6, 5, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 7, 1, 6, 5, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 7, 1, 6, 5, 3] := by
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
    · have hstart : s.encode = [3, 7, 4, 0, 2, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 5, 4, 0, 2, 1, 7, 6] = [[1, 0, 4, 5, 2, 3, 7, 6], [5, 3, 4, 1, 2, 0, 7, 6], [2, 5, 0, 4, 3, 1, 7, 6], [4, 5, 3, 2, 0, 1, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 5, 6, 0, 7, 1, 2, 4] = [[1, 0, 6, 5, 7, 3, 2, 4], [5, 3, 6, 1, 7, 0, 2, 4], [2, 5, 0, 6, 7, 1, 3, 4], [6, 5, 3, 2, 7, 1, 0, 4], [3, 2, 1, 0, 7, 6, 5, 4], [3, 6, 5, 0, 7, 2, 1, 4], [3, 4, 6, 0, 1, 7, 2, 5], [3, 7, 6, 0, 5, 4, 2, 1], [3, 5, 4, 0, 2, 1, 7, 6], [3, 5, 7, 0, 6, 1, 4, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 5, 7, 3, 2, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 5, 6, 7, 2, 3, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 5, 6, 7, 2, 3, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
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
    · have hstart : s.encode = [5, 3, 6, 1, 7, 0, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 6, 7, 1, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 3, 2, 7, 1, 0, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 6, 3, 2, 7, 0, 1, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 6, 3, 2, 7, 0, 1, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 5, 0, 7, 2, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 7, 6, 5, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 7, 6, 5, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 3, 0, 1, 6, 7, 4, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm2 : mid2.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm3 : mid3.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [3, 6, 5, 0, 7, 2, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 6, 0, 1, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 6, 0, 5, 4, 2, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 6, 7, 0, 5, 4, 1, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 6, 7, 0, 5, 4, 1, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 7, 0, 6, 1, 4, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 7, 0, 6, 1, 4, 2] := by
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
    · have hstart : s.encode = [3, 5, 4, 0, 2, 1, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 4, 5, 0, 1, 2, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 4, 5, 0, 1, 2, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 4, 6, 0, 1, 7, 2, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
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
    · have hstart : s.encode = [3, 5, 7, 0, 6, 1, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 5, 7, 0, 6, 1, 4, 2] = [[1, 0, 7, 5, 6, 3, 4, 2], [5, 3, 7, 1, 6, 0, 4, 2], [2, 5, 0, 7, 6, 1, 4, 3], [7, 5, 3, 2, 6, 1, 4, 0], [3, 2, 1, 0, 6, 7, 4, 5], [3, 7, 5, 0, 6, 2, 4, 1], [3, 4, 7, 0, 1, 6, 5, 2], [3, 6, 7, 0, 5, 4, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 5, 6, 3, 4, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 5, 7, 6, 2, 4, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 5, 7, 6, 2, 4, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 5, 0, 7, 6, 1, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 5, 0, 7, 6, 1, 4, 3] := by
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
    · have hstart : s.encode = [5, 3, 7, 1, 6, 0, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 7, 6, 1, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 3, 2, 6, 1, 4, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 7, 3, 2, 6, 0, 4, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 7, 3, 2, 6, 0, 4, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 7, 5, 0, 6, 2, 4, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 7, 5, 0, 6, 2, 4, 1] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 6, 7, 4, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 5, 0, 7, 6, 1, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 5, 0, 7, 6, 1, 4, 3] := by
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
    · have hstart : s.encode = [3, 7, 5, 0, 6, 2, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 7, 0, 1, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 6, 7, 0, 5, 4, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 6, 4, 0, 2, 7, 1, 5] = [[1, 0, 4, 6, 2, 7, 3, 5], [6, 3, 4, 1, 2, 7, 0, 5], [2, 6, 0, 4, 3, 7, 1, 5], [4, 6, 3, 2, 0, 7, 1, 5], [3, 5, 4, 0, 2, 1, 7, 6], [3, 7, 4, 0, 2, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 6, 2, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 4, 1, 2, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 4, 3, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 6, 3, 2, 0, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 5, 4, 0, 2, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 4, 0, 2, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 6, 5, 0, 7, 2, 1, 4] = [[1, 0, 5, 6, 7, 2, 3, 4], [6, 3, 5, 1, 7, 2, 0, 4], [2, 6, 0, 5, 7, 3, 1, 4], [5, 6, 3, 2, 7, 0, 1, 4], [3, 4, 5, 0, 1, 2, 7, 6], [3, 7, 5, 0, 6, 2, 4, 1], [3, 6, 4, 0, 2, 7, 1, 5], [3, 6, 7, 0, 5, 4, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 6, 7, 2, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 5, 1, 7, 2, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 5, 7, 3, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 3, 2, 7, 0, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 5, 0, 1, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 5, 0, 6, 2, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 6, 4, 0, 2, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 6, 7, 0, 5, 4, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 6, 7, 0, 5, 4, 1, 2] = [[1, 0, 7, 6, 5, 4, 3, 2], [6, 3, 7, 1, 5, 4, 0, 2], [2, 6, 0, 7, 5, 4, 1, 3], [7, 6, 3, 2, 5, 4, 1, 0], [3, 2, 1, 0, 5, 4, 7, 6], [3, 7, 6, 0, 5, 4, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 6, 7, 5, 4, 2, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 6, 7, 5, 4, 2, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 7, 5, 4, 1, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 7, 5, 4, 1, 3] := by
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
    · have hstart : s.encode = [6, 3, 7, 1, 5, 4, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 7, 5, 4, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 3, 2, 5, 4, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 3, 2, 5, 4, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 7, 6, 0, 5, 4, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 7, 6, 0, 5, 4, 2, 1] := by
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
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 5, 4, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 5, 4, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 7, 5, 4, 1, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 7, 5, 4, 1, 3] := by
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
    · have hstart : s.encode = [3, 7, 6, 0, 5, 4, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 7, 4, 0, 2, 6, 5, 1] = [[1, 0, 4, 7, 2, 6, 5, 3], [7, 3, 4, 1, 2, 6, 5, 0], [2, 7, 0, 4, 3, 6, 5, 1], [4, 7, 3, 2, 0, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 7, 2, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 4, 1, 2, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 4, 3, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 7, 3, 2, 0, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 7, 5, 0, 6, 2, 4, 1] = [[1, 0, 5, 7, 6, 2, 4, 3], [7, 3, 5, 1, 6, 2, 4, 0], [2, 7, 0, 5, 6, 3, 4, 1], [5, 7, 3, 2, 6, 0, 4, 1], [3, 7, 4, 0, 2, 6, 5, 1], [3, 7, 6, 0, 5, 4, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 7, 6, 2, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 5, 1, 6, 2, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 5, 6, 3, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 3, 2, 6, 0, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 4, 0, 2, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 6, 0, 5, 4, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [3, 7, 6, 0, 5, 4, 2, 1] = [[1, 0, 6, 7, 5, 4, 2, 3], [7, 3, 6, 1, 5, 4, 2, 0], [2, 7, 0, 6, 5, 4, 3, 1], [6, 7, 3, 2, 5, 4, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 7, 5, 4, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 6, 1, 5, 4, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 6, 5, 4, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 3, 2, 5, 4, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 2, 1, 5, 0, 3, 7, 6] = [[3, 2, 1, 0, 5, 4, 7, 6], [5, 2, 1, 4, 3, 0, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 2, 1, 6, 0, 7, 3, 5] = [[3, 2, 1, 0, 6, 7, 4, 5], [6, 2, 1, 4, 3, 7, 0, 5], [4, 2, 1, 5, 0, 3, 7, 6], [4, 2, 1, 7, 0, 6, 5, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 4, 3, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 7, 0, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 2, 1, 7, 0, 6, 5, 3] = [[3, 2, 1, 0, 7, 6, 5, 4], [7, 2, 1, 4, 3, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 3, 5, 1, 0, 2, 7, 6] = [[2, 3, 0, 1, 5, 4, 7, 6], [5, 3, 4, 1, 2, 0, 7, 6], [4, 2, 1, 5, 0, 3, 7, 6], [4, 5, 3, 2, 0, 1, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 3, 6, 1, 0, 7, 2, 5] = [[2, 3, 0, 1, 6, 7, 4, 5], [6, 3, 4, 1, 2, 7, 0, 5], [4, 2, 1, 6, 0, 7, 3, 5], [4, 6, 3, 2, 0, 7, 1, 5], [4, 3, 5, 1, 0, 2, 7, 6], [4, 3, 7, 1, 0, 6, 5, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 4, 1, 2, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 6, 0, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 6, 3, 2, 0, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 5, 1, 0, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 7, 1, 0, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 3, 7, 1, 0, 6, 5, 2] = [[2, 3, 0, 1, 7, 6, 5, 4], [7, 3, 4, 1, 2, 6, 5, 0], [4, 2, 1, 7, 0, 6, 5, 3], [4, 7, 3, 2, 0, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 4, 1, 2, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 7, 0, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 7, 3, 2, 0, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 5, 3, 2, 0, 1, 7, 6] = [[1, 0, 3, 2, 5, 4, 7, 6], [5, 4, 3, 2, 1, 0, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 5, 6, 7, 0, 1, 2, 3] = [[1, 0, 6, 7, 5, 4, 2, 3], [5, 4, 6, 7, 1, 0, 2, 3], [2, 5, 0, 7, 6, 1, 4, 3], [6, 5, 4, 7, 2, 1, 0, 3], [3, 5, 6, 0, 7, 1, 2, 4], [7, 5, 6, 4, 3, 1, 2, 0], [4, 2, 1, 7, 0, 6, 5, 3], [4, 6, 5, 7, 0, 2, 1, 3], [4, 3, 6, 1, 0, 7, 2, 5], [4, 7, 6, 5, 0, 3, 2, 1], [4, 5, 3, 2, 0, 1, 7, 6], [4, 5, 7, 6, 0, 1, 3, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 7, 5, 4, 2, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 5, 7, 6, 2, 4, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 5, 7, 6, 2, 4, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [1, 0, 5, 6, 7, 2, 3, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [1, 0, 5, 6, 7, 2, 3, 4] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm2 : mid2.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [3, 5, 6, 0, 7, 1, 2, 4]).get (by decide +kernel)
      have hm3 : mid3.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [5, 4, 6, 7, 1, 0, 2, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 7, 6, 1, 4, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 6, 0, 7, 1, 2, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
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
    · have hstart : s.encode = [6, 5, 4, 7, 2, 1, 0, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 6, 4, 7, 2, 0, 1, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 6, 4, 7, 2, 0, 1, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 6, 5, 7, 0, 2, 1, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 6, 5, 7, 0, 2, 1, 3] := by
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
    · have hstart : s.encode = [3, 5, 6, 0, 7, 1, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 6, 4, 3, 1, 2, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 7, 6, 4, 3, 0, 2, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 7, 6, 4, 3, 0, 2, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 7, 6, 5, 0, 3, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 7, 6, 5, 0, 3, 2, 1] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [4, 6, 7, 5, 0, 3, 1, 2]).get (by decide +kernel)
      have hm2 : mid2.encode = [4, 6, 7, 5, 0, 3, 1, 2] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [4, 5, 7, 6, 0, 1, 3, 2]).get (by decide +kernel)
      have hm3 : mid3.encode = [4, 5, 7, 6, 0, 1, 3, 2] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [4, 2, 1, 7, 0, 6, 5, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 4, 0, 7, 1, 6, 5, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 4, 0, 7, 1, 6, 5, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm2 : mid2.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [3, 5, 6, 0, 7, 1, 2, 4]).get (by decide +kernel)
      have hm3 : mid3.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [4, 6, 5, 7, 0, 2, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 6, 1, 0, 7, 2, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 4, 6, 0, 1, 7, 2, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 6, 0, 7, 1, 2, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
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
    · have hstart : s.encode = [4, 7, 6, 5, 0, 3, 2, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 6, 7, 5, 0, 3, 1, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 6, 7, 5, 0, 3, 1, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 5, 7, 6, 0, 1, 3, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 5, 7, 6, 0, 1, 3, 2] := by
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
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 5, 4, 0, 2, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 5, 4, 0, 2, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 4, 5, 0, 1, 2, 7, 6]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 4, 5, 0, 1, 2, 7, 6] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [3, 4, 6, 0, 1, 7, 2, 5]).get (by decide +kernel)
      have hm2 : mid2.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [3, 5, 6, 0, 7, 1, 2, 4]).get (by decide +kernel)
      have hm3 : mid3.encode = [3, 5, 6, 0, 7, 1, 2, 4] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [4, 5, 7, 6, 0, 1, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 5, 7, 6, 0, 1, 3, 2] = [[1, 0, 7, 6, 5, 4, 3, 2], [5, 4, 7, 6, 1, 0, 3, 2], [2, 5, 0, 6, 7, 1, 3, 4], [7, 5, 4, 6, 2, 1, 3, 0], [3, 5, 7, 0, 6, 1, 4, 2], [6, 5, 7, 4, 3, 1, 0, 2], [4, 2, 1, 6, 0, 7, 3, 5], [4, 7, 5, 6, 0, 2, 3, 1], [4, 3, 7, 1, 0, 6, 5, 2], [4, 6, 7, 5, 0, 3, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 6, 5, 4, 3, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 6, 7, 5, 4, 2, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 6, 7, 5, 4, 2, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [1, 0, 5, 7, 6, 2, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [1, 0, 5, 7, 6, 2, 4, 3] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [1, 0, 5, 6, 7, 2, 3, 4]).get (by decide +kernel)
      have hm2 : mid2.encode = [1, 0, 5, 6, 7, 2, 3, 4] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm3 : mid3.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [5, 4, 7, 6, 1, 0, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 5, 0, 6, 7, 1, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 4, 6, 2, 1, 3, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 7, 4, 6, 2, 0, 3, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 7, 4, 6, 2, 0, 3, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 7, 5, 6, 0, 2, 3, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 7, 5, 6, 0, 2, 3, 1] := by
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
    · have hstart : s.encode = [3, 5, 7, 0, 6, 1, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 7, 4, 3, 1, 0, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 6, 7, 4, 3, 0, 1, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 6, 7, 4, 3, 0, 1, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 6, 7, 5, 0, 3, 1, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 6, 7, 5, 0, 3, 1, 2] := by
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
    · have hstart : s.encode = [4, 2, 1, 6, 0, 7, 3, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 5, 0, 6, 7, 1, 3, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 5, 0, 6, 7, 1, 3, 4] := by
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
    · have hstart : s.encode = [4, 7, 5, 6, 0, 2, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 7, 1, 0, 6, 5, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 4, 7, 0, 1, 6, 5, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 4, 7, 0, 1, 6, 5, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 7, 0, 6, 1, 4, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 7, 0, 6, 1, 4, 2] := by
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
    · have hstart : s.encode = [4, 6, 7, 5, 0, 3, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 6, 3, 2, 0, 7, 1, 5] = [[1, 0, 3, 2, 6, 7, 4, 5], [6, 4, 3, 2, 1, 7, 0, 5], [4, 5, 3, 2, 0, 1, 7, 6], [4, 7, 3, 2, 0, 6, 5, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 4, 3, 2, 1, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 7, 3, 2, 0, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 6, 5, 7, 0, 2, 1, 3] = [[1, 0, 5, 7, 6, 2, 4, 3], [6, 4, 5, 7, 1, 2, 0, 3], [2, 6, 0, 7, 5, 4, 1, 3], [5, 6, 4, 7, 2, 0, 1, 3], [3, 6, 5, 0, 7, 2, 1, 4], [7, 6, 5, 4, 3, 2, 1, 0], [4, 3, 5, 1, 0, 2, 7, 6], [4, 7, 5, 6, 0, 2, 3, 1], [4, 6, 3, 2, 0, 7, 1, 5], [4, 6, 7, 5, 0, 3, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 7, 6, 2, 4, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 5, 6, 7, 2, 3, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 5, 6, 7, 2, 3, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 5, 0, 7, 2, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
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
    · have hstart : s.encode = [6, 4, 5, 7, 1, 2, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 7, 5, 4, 1, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 6, 0, 5, 7, 3, 1, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 6, 0, 5, 7, 3, 1, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 5, 0, 7, 2, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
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
    · have hstart : s.encode = [5, 6, 4, 7, 2, 0, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 6, 5, 0, 7, 2, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 5, 4, 3, 2, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 5, 4, 3, 2, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 7, 6, 4, 3, 0, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 7, 6, 4, 3, 0, 2, 1] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [4, 7, 6, 5, 0, 3, 2, 1]).get (by decide +kernel)
      have hm2 : mid2.encode = [4, 7, 6, 5, 0, 3, 2, 1] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [4, 6, 7, 5, 0, 3, 1, 2]).get (by decide +kernel)
      have hm3 : mid3.encode = [4, 6, 7, 5, 0, 3, 1, 2] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [4, 3, 5, 1, 0, 2, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 4, 5, 0, 1, 2, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 4, 5, 0, 1, 2, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 5, 0, 7, 2, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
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
    · have hstart : s.encode = [4, 7, 5, 6, 0, 2, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 6, 3, 2, 0, 7, 1, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 6, 4, 0, 2, 7, 1, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 6, 4, 0, 2, 7, 1, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 5, 0, 7, 2, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 5, 0, 7, 2, 1, 4] := by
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
    · have hstart : s.encode = [4, 6, 7, 5, 0, 3, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 6, 7, 5, 0, 3, 1, 2] = [[1, 0, 7, 5, 6, 3, 4, 2], [6, 4, 7, 5, 1, 3, 0, 2], [2, 6, 0, 5, 7, 3, 1, 4], [7, 6, 4, 5, 2, 3, 1, 0], [3, 6, 7, 0, 5, 4, 1, 2], [5, 6, 7, 4, 3, 0, 1, 2], [4, 2, 1, 5, 0, 3, 7, 6], [4, 7, 6, 5, 0, 3, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 5, 6, 3, 4, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 6, 5, 7, 3, 2, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 6, 5, 7, 3, 2, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 5, 7, 3, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 5, 7, 3, 1, 4] := by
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
    · have hstart : s.encode = [6, 4, 7, 5, 1, 3, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 5, 7, 3, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 4, 5, 2, 3, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 4, 5, 2, 3, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 4, 5, 2, 3, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 7, 6, 5, 0, 3, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 7, 6, 5, 0, 3, 2, 1] := by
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
    · have hstart : s.encode = [3, 6, 7, 0, 5, 4, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 7, 4, 3, 0, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 4, 0, 5, 1, 3, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 4, 0, 5, 1, 3, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 5, 7, 3, 1, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 5, 7, 3, 1, 4] := by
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
    · have hstart : s.encode = [4, 7, 6, 5, 0, 3, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 7, 3, 2, 0, 6, 5, 1] = [[1, 0, 3, 2, 7, 6, 5, 4], [7, 4, 3, 2, 1, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 7, 5, 6, 0, 2, 3, 1] = [[1, 0, 5, 6, 7, 2, 3, 4], [7, 4, 5, 6, 1, 2, 3, 0], [2, 7, 0, 6, 5, 4, 3, 1], [5, 7, 4, 6, 2, 0, 3, 1], [3, 7, 5, 0, 6, 2, 4, 1], [6, 7, 5, 4, 3, 2, 0, 1], [4, 7, 3, 2, 0, 6, 5, 1], [4, 7, 6, 5, 0, 3, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 5, 6, 7, 2, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 5, 6, 1, 2, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 6, 5, 4, 3, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 7, 0, 5, 6, 3, 4, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 7, 0, 5, 6, 3, 4, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 7, 5, 0, 6, 2, 4, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 7, 5, 0, 6, 2, 4, 1] := by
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
    · have hstart : s.encode = [5, 7, 4, 6, 2, 0, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 5, 0, 6, 2, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 5, 4, 3, 2, 0, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 7, 6, 4, 3, 0, 2, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 7, 6, 4, 3, 0, 2, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 7, 6, 5, 0, 3, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 7, 6, 5, 0, 3, 2, 1] := by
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
    · have hstart : s.encode = [4, 7, 3, 2, 0, 6, 5, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 7, 4, 0, 2, 6, 5, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 7, 4, 0, 2, 6, 5, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 7, 5, 0, 6, 2, 4, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 7, 5, 0, 6, 2, 4, 1] := by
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
    · have hstart : s.encode = [4, 7, 6, 5, 0, 3, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [4, 7, 6, 5, 0, 3, 2, 1] = [[1, 0, 6, 5, 7, 3, 2, 4], [7, 4, 6, 5, 1, 3, 2, 0], [2, 7, 0, 5, 6, 3, 4, 1], [6, 7, 4, 5, 2, 3, 0, 1], [3, 7, 6, 0, 5, 4, 2, 1], [5, 7, 6, 4, 3, 0, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 5, 7, 3, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 6, 5, 1, 3, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 5, 6, 3, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 4, 5, 2, 3, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 6, 0, 5, 4, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 6, 4, 3, 0, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 2, 1, 4, 3, 0, 7, 6] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [5, 2, 1, 6, 7, 0, 3, 4] = [[3, 2, 1, 0, 7, 6, 5, 4], [6, 2, 1, 5, 7, 3, 0, 4], [4, 2, 1, 6, 0, 7, 3, 5], [7, 2, 1, 6, 5, 4, 3, 0], [5, 2, 1, 4, 3, 0, 7, 6], [5, 2, 1, 7, 6, 0, 4, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 2, 1, 0, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 2, 1, 0, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 2, 1, 6, 0, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 2, 1, 6, 0, 7, 3, 5] := by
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
    · have hstart : s.encode = [6, 2, 1, 5, 7, 3, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 6, 0, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 2, 1, 7, 5, 4, 0, 3]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 2, 1, 7, 5, 4, 0, 3] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 2, 1, 7, 6, 0, 4, 3]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 2, 1, 7, 6, 0, 4, 3] := by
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
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 2, 1, 5, 0, 3, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 2, 1, 5, 0, 3, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 2, 1, 6, 0, 7, 3, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 2, 1, 6, 0, 7, 3, 5] := by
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
    · have hstart : s.encode = [5, 2, 1, 7, 6, 0, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 2, 1, 7, 6, 0, 4, 3] = [[3, 2, 1, 0, 6, 7, 4, 5], [7, 2, 1, 5, 6, 3, 4, 0], [4, 2, 1, 7, 0, 6, 5, 3], [6, 2, 1, 7, 5, 4, 0, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 5, 6, 3, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 2, 1, 7, 0, 6, 5, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 7, 5, 4, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 3, 4, 1, 2, 0, 7, 6] = [[5, 2, 1, 4, 3, 0, 7, 6], [5, 4, 3, 2, 1, 0, 7, 6]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 3, 6, 1, 7, 0, 2, 4] = [[2, 3, 0, 1, 7, 6, 5, 4], [6, 3, 5, 1, 7, 2, 0, 4], [4, 3, 6, 1, 0, 7, 2, 5], [7, 3, 6, 1, 5, 4, 2, 0], [5, 2, 1, 6, 7, 0, 3, 4], [5, 6, 3, 2, 7, 0, 1, 4], [5, 3, 4, 1, 2, 0, 7, 6], [5, 3, 7, 1, 6, 0, 4, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 3, 0, 1, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 3, 0, 1, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 3, 6, 1, 0, 7, 2, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 3, 6, 1, 0, 7, 2, 5] := by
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
    · have hstart : s.encode = [6, 3, 5, 1, 7, 2, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 6, 1, 0, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 6, 1, 5, 4, 2, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 3, 7, 1, 5, 4, 0, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 3, 7, 1, 5, 4, 0, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 3, 7, 1, 6, 0, 4, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 3, 7, 1, 6, 0, 4, 2] := by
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
    · have hstart : s.encode = [5, 2, 1, 6, 7, 0, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 3, 2, 7, 0, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 3, 5, 1, 0, 2, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 3, 5, 1, 0, 2, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 3, 6, 1, 0, 7, 2, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 3, 6, 1, 0, 7, 2, 5] := by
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
    · have hstart : s.encode = [5, 3, 7, 1, 6, 0, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 3, 7, 1, 6, 0, 4, 2] = [[2, 3, 0, 1, 6, 7, 4, 5], [7, 3, 5, 1, 6, 2, 4, 0], [4, 3, 7, 1, 0, 6, 5, 2], [6, 3, 7, 1, 5, 4, 0, 2], [5, 2, 1, 7, 6, 0, 4, 3], [5, 7, 3, 2, 6, 0, 4, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 5, 1, 6, 2, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 3, 7, 1, 0, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 7, 1, 5, 4, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 7, 6, 0, 4, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 3, 2, 6, 0, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 4, 3, 2, 1, 0, 7, 6] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [5, 4, 6, 7, 1, 0, 2, 3] = [[2, 4, 0, 7, 1, 6, 5, 3], [6, 4, 5, 7, 1, 2, 0, 3], [3, 4, 6, 0, 1, 7, 2, 5], [7, 4, 6, 5, 1, 3, 2, 0], [5, 2, 1, 7, 6, 0, 4, 3], [5, 6, 4, 7, 2, 0, 1, 3], [5, 3, 6, 1, 7, 0, 2, 4], [5, 7, 6, 4, 3, 0, 2, 1], [5, 4, 3, 2, 1, 0, 7, 6], [5, 4, 7, 6, 1, 0, 3, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 4, 0, 7, 1, 6, 5, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 4, 0, 6, 1, 7, 3, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 4, 0, 6, 1, 7, 3, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 4, 6, 0, 1, 7, 2, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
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
    · have hstart : s.encode = [6, 4, 5, 7, 1, 2, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 6, 0, 1, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 6, 5, 1, 3, 2, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 4, 7, 5, 1, 3, 0, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 4, 7, 5, 1, 3, 0, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 4, 7, 6, 1, 0, 3, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 4, 7, 6, 1, 0, 3, 2] := by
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
    · have hstart : s.encode = [5, 2, 1, 7, 6, 0, 4, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 2, 1, 6, 7, 0, 3, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 2, 1, 6, 7, 0, 3, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 3, 6, 1, 7, 0, 2, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 3, 6, 1, 7, 0, 2, 4] := by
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
    · have hstart : s.encode = [5, 6, 4, 7, 2, 0, 1, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 6, 1, 7, 0, 2, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 6, 4, 3, 0, 2, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [5, 6, 7, 4, 3, 0, 1, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [5, 6, 7, 4, 3, 0, 1, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 4, 7, 6, 1, 0, 3, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 4, 7, 6, 1, 0, 3, 2] := by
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
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 5, 3, 2, 0, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 5, 3, 2, 0, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 5, 4, 0, 2, 1, 7, 6]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 5, 4, 0, 2, 1, 7, 6] := by
        dsimp [mid1]
        decide +kernel
      let mid2 : Matching 4 := (fromList 4 [3, 4, 5, 0, 1, 2, 7, 6]).get (by decide +kernel)
      have hm2 : mid2.encode = [3, 4, 5, 0, 1, 2, 7, 6] := by
        dsimp [mid2]
        decide +kernel
      let mid3 : Matching 4 := (fromList 4 [3, 4, 6, 0, 1, 7, 2, 5]).get (by decide +kernel)
      have hm3 : mid3.encode = [3, 4, 6, 0, 1, 7, 2, 5] := by
        dsimp [mid3]
        decide +kernel
      have edge0 : Covers s mid0 := by
        unfold Covers Resolves xing
        rw [hstart, hm0]
        decide +kernel
      have edge1 : Covers mid0 mid1 := by
        unfold Covers Resolves xing
        rw [hm0, hm1]
        decide +kernel
      have edge2 : Covers mid1 mid2 := by
        unfold Covers Resolves xing
        rw [hm1, hm2]
        decide +kernel
      have edge3 : Covers mid2 mid3 := by
        unfold Covers Resolves xing
        rw [hm2, hm3]
        decide +kernel
      have edge4 : Covers mid3 t := by
        unfold Covers Resolves xing
        rw [hm3, ht]
        decide +kernel
      exact (((((Relation.ReflTransGen.single edge0).trans (Relation.ReflTransGen.single edge1)).trans (Relation.ReflTransGen.single edge2)).trans (Relation.ReflTransGen.single edge3)).trans (Relation.ReflTransGen.single edge4))
    · have hstart : s.encode = [5, 4, 7, 6, 1, 0, 3, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 4, 7, 6, 1, 0, 3, 2] = [[2, 4, 0, 6, 1, 7, 3, 5], [7, 4, 5, 6, 1, 2, 3, 0], [3, 4, 7, 0, 1, 6, 5, 2], [6, 4, 7, 5, 1, 3, 0, 2], [5, 2, 1, 6, 7, 0, 3, 4], [5, 7, 4, 6, 2, 0, 3, 1], [5, 3, 7, 1, 6, 0, 4, 2], [5, 6, 7, 4, 3, 0, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 4, 0, 6, 1, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 5, 6, 1, 2, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 4, 7, 0, 1, 6, 5, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 4, 7, 5, 1, 3, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 2, 1, 6, 7, 0, 3, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 4, 6, 2, 0, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 3, 7, 1, 6, 0, 4, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 7, 4, 3, 0, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 6, 3, 2, 7, 0, 1, 4] = [[1, 0, 3, 2, 7, 6, 5, 4], [6, 5, 3, 2, 7, 1, 0, 4], [4, 6, 3, 2, 0, 7, 1, 5], [7, 6, 3, 2, 5, 4, 1, 0], [5, 4, 3, 2, 1, 0, 7, 6], [5, 7, 3, 2, 6, 0, 4, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 7, 6, 5, 4] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 3, 2, 6, 7, 4, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 3, 2, 6, 7, 4, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 6, 3, 2, 0, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 6, 3, 2, 0, 7, 1, 5] := by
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
    · have hstart : s.encode = [6, 5, 3, 2, 7, 1, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 6, 3, 2, 0, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 3, 2, 5, 4, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 3, 2, 5, 4, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 7, 3, 2, 6, 0, 4, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 7, 3, 2, 6, 0, 4, 1] := by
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
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [4, 5, 3, 2, 0, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [4, 5, 3, 2, 0, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [4, 6, 3, 2, 0, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [4, 6, 3, 2, 0, 7, 1, 5] := by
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
    · have hstart : s.encode = [5, 7, 3, 2, 6, 0, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 6, 4, 7, 2, 0, 1, 3] = [[1, 0, 4, 7, 2, 6, 5, 3], [6, 5, 4, 7, 2, 1, 0, 3], [3, 6, 4, 0, 2, 7, 1, 5], [7, 6, 4, 5, 2, 3, 1, 0], [5, 3, 4, 1, 2, 0, 7, 6], [5, 7, 4, 6, 2, 0, 3, 1], [5, 6, 3, 2, 7, 0, 1, 4], [5, 6, 7, 4, 3, 0, 1, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 7, 2, 6, 5, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 4, 6, 2, 7, 3, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 4, 6, 2, 7, 3, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 4, 0, 2, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 4, 0, 2, 7, 1, 5] := by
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
    · have hstart : s.encode = [6, 5, 4, 7, 2, 1, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 6, 4, 0, 2, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 4, 5, 2, 3, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 4, 5, 2, 3, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 4, 5, 2, 3, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 7, 4, 6, 2, 0, 3, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 7, 4, 6, 2, 0, 3, 1] := by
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
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [3, 5, 4, 0, 2, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [3, 5, 4, 0, 2, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [3, 6, 4, 0, 2, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [3, 6, 4, 0, 2, 7, 1, 5] := by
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
    · have hstart : s.encode = [5, 7, 4, 6, 2, 0, 3, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 3, 2, 7, 0, 1, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 6, 7, 4, 3, 0, 1, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 6, 7, 4, 3, 0, 1, 2] = [[1, 0, 7, 4, 3, 6, 5, 2], [6, 5, 7, 4, 3, 1, 0, 2], [2, 6, 0, 4, 3, 7, 1, 5], [7, 6, 5, 4, 3, 2, 1, 0], [5, 2, 1, 4, 3, 0, 7, 6], [5, 7, 6, 4, 3, 0, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 7, 4, 3, 6, 5, 2] := hs
      let mid0 : Matching 4 := (fromList 4 [1, 0, 6, 4, 3, 7, 2, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [1, 0, 6, 4, 3, 7, 2, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 4, 3, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 4, 3, 7, 1, 5] := by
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
    · have hstart : s.encode = [6, 5, 7, 4, 3, 1, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 6, 0, 4, 3, 7, 1, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 7, 5, 4, 3, 2, 0, 1]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 7, 5, 4, 3, 2, 0, 1] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [5, 7, 6, 4, 3, 0, 2, 1]).get (by decide +kernel)
      have hm1 : mid1.encode = [5, 7, 6, 4, 3, 0, 2, 1] := by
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
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      let mid0 : Matching 4 := (fromList 4 [2, 5, 0, 4, 3, 1, 7, 6]).get (by decide +kernel)
      have hm0 : mid0.encode = [2, 5, 0, 4, 3, 1, 7, 6] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [2, 6, 0, 4, 3, 7, 1, 5]).get (by decide +kernel)
      have hm1 : mid1.encode = [2, 6, 0, 4, 3, 7, 1, 5] := by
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
    · have hstart : s.encode = [5, 7, 6, 4, 3, 0, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 7, 3, 2, 6, 0, 4, 1] = [[1, 0, 3, 2, 6, 7, 4, 5], [7, 5, 3, 2, 6, 1, 4, 0], [4, 7, 3, 2, 0, 6, 5, 1], [6, 7, 3, 2, 5, 4, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 6, 7, 4, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 3, 2, 6, 1, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [4, 7, 3, 2, 0, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 3, 2, 5, 4, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 7, 4, 6, 2, 0, 3, 1] = [[1, 0, 4, 6, 2, 7, 3, 5], [7, 5, 4, 6, 2, 1, 3, 0], [3, 7, 4, 0, 2, 6, 5, 1], [6, 7, 4, 5, 2, 3, 0, 1], [5, 7, 3, 2, 6, 0, 4, 1], [5, 7, 6, 4, 3, 0, 2, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 6, 2, 7, 3, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 4, 6, 2, 1, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [3, 7, 4, 0, 2, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 4, 5, 2, 3, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 3, 2, 6, 0, 4, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [5, 7, 6, 4, 3, 0, 2, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [5, 7, 6, 4, 3, 0, 2, 1] = [[1, 0, 6, 4, 3, 7, 2, 5], [7, 5, 6, 4, 3, 1, 2, 0], [2, 7, 0, 4, 3, 6, 5, 1], [6, 7, 5, 4, 3, 2, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 6, 4, 3, 7, 2, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 6, 4, 3, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [2, 7, 0, 4, 3, 6, 5, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 5, 4, 3, 2, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 2, 1, 4, 3, 7, 0, 5] = [[5, 2, 1, 4, 3, 0, 7, 6], [7, 2, 1, 4, 3, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [5, 2, 1, 4, 3, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 2, 1, 5, 7, 3, 0, 4] = [[4, 2, 1, 5, 0, 3, 7, 6], [7, 2, 1, 5, 6, 3, 4, 0], [6, 2, 1, 4, 3, 7, 0, 5], [6, 2, 1, 7, 5, 4, 0, 3]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [4, 2, 1, 5, 0, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 5, 6, 3, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 4, 3, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 7, 5, 4, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 2, 1, 7, 5, 4, 0, 3] = [[3, 2, 1, 0, 5, 4, 7, 6], [7, 2, 1, 6, 5, 4, 3, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [3, 2, 1, 0, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 3, 4, 1, 2, 7, 0, 5] = [[5, 3, 4, 1, 2, 0, 7, 6], [7, 3, 4, 1, 2, 6, 5, 0], [6, 2, 1, 4, 3, 7, 0, 5], [6, 4, 3, 2, 1, 7, 0, 5]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [5, 3, 4, 1, 2, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 4, 1, 2, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 4, 3, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 4, 3, 2, 1, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 3, 5, 1, 7, 2, 0, 4] = [[4, 3, 5, 1, 0, 2, 7, 6], [7, 3, 5, 1, 6, 2, 4, 0], [6, 2, 1, 5, 7, 3, 0, 4], [6, 5, 3, 2, 7, 1, 0, 4], [6, 3, 4, 1, 2, 7, 0, 5], [6, 3, 7, 1, 5, 4, 0, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [4, 3, 5, 1, 0, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 5, 1, 6, 2, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 5, 7, 3, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 3, 2, 7, 1, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 4, 1, 2, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 7, 1, 5, 4, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 3, 7, 1, 5, 4, 0, 2] = [[2, 3, 0, 1, 5, 4, 7, 6], [7, 3, 6, 1, 5, 4, 2, 0], [6, 2, 1, 7, 5, 4, 0, 3], [6, 7, 3, 2, 5, 4, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [2, 3, 0, 1, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 6, 1, 5, 4, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 7, 5, 4, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 3, 2, 5, 4, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 4, 3, 2, 1, 7, 0, 5] = [[5, 4, 3, 2, 1, 0, 7, 6], [7, 4, 3, 2, 1, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [5, 4, 3, 2, 1, 0, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 4, 5, 7, 1, 2, 0, 3] = [[3, 4, 5, 0, 1, 2, 7, 6], [7, 4, 5, 6, 1, 2, 3, 0], [6, 2, 1, 7, 5, 4, 0, 3], [6, 5, 4, 7, 2, 1, 0, 3], [6, 3, 5, 1, 7, 2, 0, 4], [6, 7, 5, 4, 3, 2, 0, 1], [6, 4, 3, 2, 1, 7, 0, 5], [6, 4, 7, 5, 1, 3, 0, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [3, 4, 5, 0, 1, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 5, 6, 1, 2, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 7, 5, 4, 0, 3] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 2, 1, 5, 7, 3, 0, 4]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 2, 1, 5, 7, 3, 0, 4] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [6, 3, 5, 1, 7, 2, 0, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [6, 3, 5, 1, 7, 2, 0, 4] := by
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
    · have hstart : s.encode = [6, 5, 4, 7, 2, 1, 0, 3] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 5, 1, 7, 2, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 5, 4, 3, 2, 0, 1] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 5, 7, 4, 3, 1, 0, 2]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 5, 7, 4, 3, 1, 0, 2] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [6, 4, 7, 5, 1, 3, 0, 2]).get (by decide +kernel)
      have hm1 : mid1.encode = [6, 4, 7, 5, 1, 3, 0, 2] := by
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
    · have hstart : s.encode = [6, 4, 3, 2, 1, 7, 0, 5] := hs
      let mid0 : Matching 4 := (fromList 4 [6, 3, 4, 1, 2, 7, 0, 5]).get (by decide +kernel)
      have hm0 : mid0.encode = [6, 3, 4, 1, 2, 7, 0, 5] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [6, 3, 5, 1, 7, 2, 0, 4]).get (by decide +kernel)
      have hm1 : mid1.encode = [6, 3, 5, 1, 7, 2, 0, 4] := by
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
    · have hstart : s.encode = [6, 4, 7, 5, 1, 3, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 4, 7, 5, 1, 3, 0, 2] = [[2, 4, 0, 5, 1, 3, 7, 6], [7, 4, 6, 5, 1, 3, 2, 0], [6, 2, 1, 5, 7, 3, 0, 4], [6, 7, 4, 5, 2, 3, 0, 1], [6, 3, 7, 1, 5, 4, 0, 2], [6, 5, 7, 4, 3, 1, 0, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [2, 4, 0, 5, 1, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 6, 5, 1, 3, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 5, 7, 3, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 4, 5, 2, 3, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 7, 1, 5, 4, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 7, 4, 3, 1, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 5, 3, 2, 7, 1, 0, 4] = [[4, 5, 3, 2, 0, 1, 7, 6], [7, 5, 3, 2, 6, 1, 4, 0], [6, 4, 3, 2, 1, 7, 0, 5], [6, 7, 3, 2, 5, 4, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [4, 5, 3, 2, 0, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 3, 2, 6, 1, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 4, 3, 2, 1, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 3, 2, 5, 4, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 5, 4, 7, 2, 1, 0, 3] = [[3, 5, 4, 0, 2, 1, 7, 6], [7, 5, 4, 6, 2, 1, 3, 0], [6, 3, 4, 1, 2, 7, 0, 5], [6, 7, 4, 5, 2, 3, 0, 1], [6, 5, 3, 2, 7, 1, 0, 4], [6, 5, 7, 4, 3, 1, 0, 2]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [3, 5, 4, 0, 2, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 4, 6, 2, 1, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 3, 4, 1, 2, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 4, 5, 2, 3, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 3, 2, 7, 1, 0, 4] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 5, 7, 4, 3, 1, 0, 2] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 5, 7, 4, 3, 1, 0, 2] = [[2, 5, 0, 4, 3, 1, 7, 6], [7, 5, 6, 4, 3, 1, 2, 0], [6, 2, 1, 4, 3, 7, 0, 5], [6, 7, 5, 4, 3, 2, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [2, 5, 0, 4, 3, 1, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 6, 4, 3, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 2, 1, 4, 3, 7, 0, 5] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 5, 4, 3, 2, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 7, 3, 2, 5, 4, 0, 1] = [[1, 0, 3, 2, 5, 4, 7, 6], [7, 6, 3, 2, 5, 4, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 3, 2, 5, 4, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 7, 4, 5, 2, 3, 0, 1] = [[1, 0, 4, 5, 2, 3, 7, 6], [7, 6, 4, 5, 2, 3, 1, 0], [6, 7, 3, 2, 5, 4, 0, 1], [6, 7, 5, 4, 3, 2, 0, 1]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [1, 0, 4, 5, 2, 3, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 4, 5, 2, 3, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 3, 2, 5, 4, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [6, 7, 5, 4, 3, 2, 0, 1] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [6, 7, 5, 4, 3, 2, 0, 1] = [[1, 0, 5, 4, 3, 2, 7, 6], [7, 6, 5, 4, 3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [1, 0, 5, 4, 3, 2, 7, 6] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 2, 1, 4, 3, 6, 5, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [7, 2, 1, 5, 6, 3, 4, 0] = [[7, 2, 1, 4, 3, 6, 5, 0], [7, 2, 1, 6, 5, 4, 3, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 2, 1, 6, 5, 4, 3, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [7, 3, 4, 1, 2, 6, 5, 0] = [[7, 2, 1, 4, 3, 6, 5, 0], [7, 4, 3, 2, 1, 6, 5, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 3, 5, 1, 6, 2, 4, 0] = [[7, 2, 1, 5, 6, 3, 4, 0], [7, 5, 3, 2, 6, 1, 4, 0], [7, 3, 4, 1, 2, 6, 5, 0], [7, 3, 6, 1, 5, 4, 2, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [7, 2, 1, 5, 6, 3, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 3, 2, 6, 1, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 4, 1, 2, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 6, 1, 5, 4, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 3, 6, 1, 5, 4, 2, 0] = [[7, 2, 1, 6, 5, 4, 3, 0], [7, 6, 3, 2, 5, 4, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 4, 3, 2, 1, 6, 5, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [7, 4, 5, 6, 1, 2, 3, 0] = [[7, 2, 1, 6, 5, 4, 3, 0], [7, 5, 4, 6, 2, 1, 3, 0], [7, 3, 5, 1, 6, 2, 4, 0], [7, 6, 5, 4, 3, 2, 1, 0], [7, 4, 3, 2, 1, 6, 5, 0], [7, 4, 6, 5, 1, 3, 2, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs | hs | hs
    · have hstart : s.encode = [7, 2, 1, 6, 5, 4, 3, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [7, 2, 1, 5, 6, 3, 4, 0]).get (by decide +kernel)
      have hm0 : mid0.encode = [7, 2, 1, 5, 6, 3, 4, 0] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [7, 3, 5, 1, 6, 2, 4, 0]).get (by decide +kernel)
      have hm1 : mid1.encode = [7, 3, 5, 1, 6, 2, 4, 0] := by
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
    · have hstart : s.encode = [7, 5, 4, 6, 2, 1, 3, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 5, 1, 6, 2, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [7, 5, 6, 4, 3, 1, 2, 0]).get (by decide +kernel)
      have hm0 : mid0.encode = [7, 5, 6, 4, 3, 1, 2, 0] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [7, 4, 6, 5, 1, 3, 2, 0]).get (by decide +kernel)
      have hm1 : mid1.encode = [7, 4, 6, 5, 1, 3, 2, 0] := by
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
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      let mid0 : Matching 4 := (fromList 4 [7, 3, 4, 1, 2, 6, 5, 0]).get (by decide +kernel)
      have hm0 : mid0.encode = [7, 3, 4, 1, 2, 6, 5, 0] := by
        dsimp [mid0]
        decide +kernel
      let mid1 : Matching 4 := (fromList 4 [7, 3, 5, 1, 6, 2, 4, 0]).get (by decide +kernel)
      have hm1 : mid1.encode = [7, 3, 5, 1, 6, 2, 4, 0] := by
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
    · have hstart : s.encode = [7, 4, 6, 5, 1, 3, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 4, 6, 5, 1, 3, 2, 0] = [[7, 2, 1, 5, 6, 3, 4, 0], [7, 6, 4, 5, 2, 3, 1, 0], [7, 3, 6, 1, 5, 4, 2, 0], [7, 5, 6, 4, 3, 1, 2, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [7, 2, 1, 5, 6, 3, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 4, 5, 2, 3, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 3, 6, 1, 5, 4, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 6, 4, 3, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 5, 3, 2, 6, 1, 4, 0] = [[7, 4, 3, 2, 1, 6, 5, 0], [7, 6, 3, 2, 5, 4, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 4, 3, 2, 1, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 5, 4, 6, 2, 1, 3, 0] = [[7, 3, 4, 1, 2, 6, 5, 0], [7, 6, 4, 5, 2, 3, 1, 0], [7, 5, 3, 2, 6, 1, 4, 0], [7, 5, 6, 4, 3, 1, 2, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs | hs | hs
    · have hstart : s.encode = [7, 3, 4, 1, 2, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 4, 5, 2, 3, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 3, 2, 6, 1, 4, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 5, 6, 4, 3, 1, 2, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 5, 6, 4, 3, 1, 2, 0] = [[7, 2, 1, 4, 3, 6, 5, 0], [7, 6, 5, 4, 3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 2, 1, 4, 3, 6, 5, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 6, 3, 2, 5, 4, 1, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · have hrs : Raw.resolutions [7, 6, 4, 5, 2, 3, 1, 0] = [[7, 6, 3, 2, 5, 4, 1, 0], [7, 6, 5, 4, 3, 2, 1, 0]] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hs | hs
    · have hstart : s.encode = [7, 6, 3, 2, 5, 4, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
    · have hstart : s.encode = [7, 6, 5, 4, 3, 2, 1, 0] := hs
      have edge0 : Covers s t := by
        unfold Covers Resolves xing
        rw [hstart, ht]
        decide +kernel
      exact (Relation.ReflTransGen.single edge0)
  · have hrs : Raw.resolutions [7, 6, 5, 4, 3, 2, 1, 0] = [] := by decide +kernel
    change s.encode ∈ Raw.resolutions t.encode at h
    rw [ht, hrs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
end OG
#print axioms OG.resolution_covered_4
