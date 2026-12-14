/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.TrigPorts

/-! Kernel-checked controls: neither hypothesis can be weakened. -/

namespace Laminar.Trig1Controls
open Laminar

/-- `N = 6` is rational, so `cyclic_value_irrational` cannot include it. -/
theorem cyclicValue_six : cyclicValue 6 = 3 := by
  unfold cyclicValue
  have h : Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 := by norm_num
  rw [h, Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem not_irrational_six : ¬ Irrational (cyclicValue 6) := by
  rw [cyclicValue_six]
  exact not_irrational_ofNat 3

/-- `N = 1` breaks the sine identity: the ratio is `0 / 0 = 0` while the value is `4`. -/
theorem sine_ratio_one : consecutiveSineRatio 1 ≠ cyclicValue 1 := by
  unfold consecutiveSineRatio cyclicValue
  have h : Real.pi / ((1 : ℕ) : ℝ) = Real.pi := by norm_num
  rw [h, Real.sin_pi, Real.cos_pi]
  norm_num

end Laminar.Trig1Controls
