/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualStackRoot
import Laminar.DualStackInterval
import Laminar.DualStackPlanar

noncomputable section
open Finset
namespace Laminar
variable {n k : ℕ}

theorem dualVolume_stacking (X : Config n k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) (x : Fin k → ℝ) (hx : x ∈ interior (hull X)) (hgen : Generic X x) :
    dualVolume (hull X) x = unionForm X K x := by
  by_cases hk : 3 ≤ k
  · exact dual_stacking_value_high X hk hgp h x hx hgen
  · have hlow : k ≤ 2 := by omega
    interval_cases k
    · exact dual_stacking_value_zero X hgp h x hx
    · exact dual_stacking_value_one X hgp h x hx hgen
    · exact dual_stacking_value_two X hgp h x hx hgen

end Laminar
