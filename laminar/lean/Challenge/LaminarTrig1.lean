/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.TrigDefs

/-! # Laminar: the torus-invariant value of the cyclic point (`rem:higherk`, row LTC-40)

These are components of the row, not the row: the identification of this value with the cross ratio of the cyclically
symmetric point stays a proof candidate. -/

namespace Laminar

/-- **`rem:higherk`:** the ratio of consecutive sines is `4 cos²(π / N)`. -/
theorem consecutive_sine_ratio (N : ℕ) (hN : 2 ≤ N) :
    consecutiveSineRatio N = cyclicValue N := by
  sorry

/-- **`rem:higherk`:** `4 cos²(π / N)` is irrational for every `N ≥ 7`. -/
theorem cyclic_value_irrational (N : ℕ) (hN : 7 ≤ N) :
    Irrational (cyclicValue N) := by
  sorry

end Laminar
