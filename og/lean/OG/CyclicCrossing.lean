/- SPDX-License-Identifier: Apache-2.0 -/
import OG.CoverBalance
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace OG.L1

theorem raw_crosses_step {m j a b c d : ℕ}
    (hj : j < m) (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) :
    Raw.crosses (Raw.step m j a,Raw.step m j b) (Raw.step m j c,Raw.step m j d) =
      Raw.crosses (a,b) (c,d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Raw.crosses,step_formula hj ha,step_formula hj hb,step_formula hj hc,step_formula hj hd,
    min_def,max_def,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

end OG.L1
