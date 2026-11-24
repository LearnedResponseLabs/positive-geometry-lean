/- SPDX-License-Identifier: Apache-2.0
Immutable L2 challenge; placeholders belong only to challenge and scaffold. -/
import PG.LinearAlgebra.Layer2.Defs
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem rayleighMaximum (H : Matrix ι ι ℝ) (hs : H.IsSymm) :
    ∃ L, RayleighMaximum H L := by sorry

theorem rayleighEquality (H : Matrix ι ι ℝ) (hs : H.IsSymm) (L : ℝ)
    (hL : RayleighMaximum H L) (x : ι → ℝ) :
    quadratic H x = L * normSq x ↔ Eigen H L x := by sorry

theorem largestEigenvalue (H : Matrix ι ι ℝ) (L : ℝ) (hL : RayleighMaximum H L)
    (μ : ℝ) (x : ι → ℝ) (hx : x ≠ 0) (he : Eigen H μ x) : μ ≤ L := by sorry

theorem absoluteQuadratic (H : Matrix ι ι ℝ) (hn : Nonnegative H) (x : ι → ℝ) :
    quadratic H x ≤ quadratic H (absVec x) := by sorry

theorem absoluteEigen (H : Matrix ι ι ℝ) (hs : H.IsSymm) (hn : Nonnegative H)
    (L : ℝ) (hL : RayleighMaximum H L) (x : ι → ℝ) (he : Eigen H L x) :
    Eigen H L (absVec x) := by sorry

theorem strictPositivity (H : Matrix ι ι ℝ) (hn : Nonnegative H) (hc : Connected H)
    (L : ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (he : Eigen H L v) :
    Positive v := by sorry

theorem sumSquaresIdentity (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (L : ℝ) (v : ι → ℝ) (hv : Positive v) (he : Eigen H L v) (x : ι → ℝ) :
    L * normSq x - quadratic H x = energy H v x := by sorry

theorem sumSquaresEquality (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) (L : ℝ) (v : ι → ℝ)
    (hv : Positive v) (he : Eigen H L v) (x : ι → ℝ) :
    quadratic H x = L * normSq x ↔ ∃ c : ℝ, ∀ i, x i / v i = c := by sorry

theorem symmetricPerron (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) :
    ∃ L v, RayleighMaximum H L ∧ Positive v ∧ normSq v = 1 ∧ Eigen H L v ∧
      (∀ w, Eigen H L w ↔ ∃ c : ℝ, w = c • v) ∧
      (∀ w, w ≠ 0 → Eigen H L w → Positive w ∨ Positive (-w)) := by sorry

/-- Conditional on a supplied vector's top-eigenvalue equation; no geometric identification. -/
theorem conditionalTopEigenvectorSign (H : Matrix ι ι ℝ) (hs : H.IsSymm)
    (hn : Nonnegative H) (hc : Connected H) (L : ℝ) (hL : RayleighMaximum H L)
    (w : ι → ℝ) (hw : w ≠ 0) (he : Eigen H L w) :
    Positive w ∨ Positive (-w) := by sorry
end PG.LinearAlgebra
