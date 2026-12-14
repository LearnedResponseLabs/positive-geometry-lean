/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Complete1
import OG.Complete2
import OG.Complete3
import OG.Complete4
import Mathlib.Tactic.IntervalCases
namespace OG
theorem catalogue_complete_small (N : ℕ) (hlo : 1 ≤ N) (hhi : N ≤ 4)
    (p : Matching N) : p.encode ∈ Raw.matchings N := by
  interval_cases N
  · exact catalogue_complete_1 p
  · exact catalogue_complete_2 p
  · exact catalogue_complete_3 p
  · exact catalogue_complete_4 p
end OG
#print axioms OG.catalogue_complete_small
