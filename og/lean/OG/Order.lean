/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Resolution1
import OG.Resolution2
import OG.Resolution3
import OG.Resolution4
import Mathlib.Tactic.IntervalCases
namespace OG

theorem resolution_covered_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (s t : Matching N) (h : Resolves s t) : Relation.ReflTransGen Covers s t := by
  interval_cases N
  · exact resolution_covered_1 s t h
  · exact resolution_covered_2 s t h
  · exact resolution_covered_3 s t h
  · exact resolution_covered_4 s t h

theorem closures_agree_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (s t : Matching N) : Relation.ReflTransGen Covers s t ↔ UncrossLE s t := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih => exact Relation.ReflTransGen.tail ih edge.1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih => exact ih.trans (resolution_covered_small N hlo hhi _ _ edge)

end OG
#print axioms OG.closures_agree_small
