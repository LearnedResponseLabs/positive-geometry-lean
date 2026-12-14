/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! # Laminar: the torus-invariant value of the cyclic point (`rem:higherk`, row LTC-40) -/

namespace Laminar

/-- The value `4 cos²(π / N)`. -/
noncomputable def cyclicValue (N : ℕ) : ℝ :=
  4 * Real.cos (Real.pi / N) ^ 2

/-- The ratio `sin²(2π / N) / sin²(π / N)`. -/
noncomputable def consecutiveSineRatio (N : ℕ) : ℝ :=
  Real.sin (2 * (Real.pi / N)) ^ 2 / Real.sin (Real.pi / N) ^ 2

end Laminar
