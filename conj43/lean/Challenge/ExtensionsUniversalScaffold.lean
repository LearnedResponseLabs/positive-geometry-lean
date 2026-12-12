/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.UniversalDefs

noncomputable section
namespace Conj43
variable {n : ℕ}

/-- `prop:kappa-monotone`, the step: the sharp constant grows with the cycle. -/
theorem kappaStar_lt_succ (m : ℕ) (hm : 3 ≤ m) (η : ℝ) (hη : 0 < η)
    (hηm : η ≤ Real.pi / ((m : ℝ) + 1)) :
    kappaStar m η < kappaStar (m + 1) η := by
  sorry

/-- `prop:kappa-monotone`, the value at the triangle: `κ*_3(η) = tan η / 3`. -/
theorem kappaStar_three (η : ℝ) (hη : 0 < η) (hη2 : η < Real.pi / 2) :
    kappaStar 3 η = Real.tan η / 3 := by
  sorry

/-- `prop:kappa-monotone`, the consequence: `κ*_m(η) ≥ tan η / 3`. -/
theorem tan_div_three_le_kappaStar (m : ℕ) (hm : 3 ≤ m) (η : ℝ) (hη : 0 < η)
    (hηm : η ≤ Real.pi / m) :
    Real.tan η / 3 ≤ kappaStar m η := by
  sorry

/-- `cor:universal-sandwich`: `(tan η / 3) L_f ⪯ H_f(θ) ⪯ cot(η) L_f`, with no partition named. -/
theorem universal_laplacian_sandwich (F : LooplessBAP n) (θ : Fin n → ℝ) (η : ℝ) (hη : 0 < η)
    (hδ : θ ∈ marginSet F η) (h : Fin n → ℝ) :
    Real.tan η / 3 * dotProduct h ((graphLaplacian F).mulVec h) ≤
        dotProduct h ((hessianMatrix F θ).mulVec h) ∧
      dotProduct h ((hessianMatrix F θ).mulVec h) ≤
        Real.cot η * dotProduct h ((graphLaplacian F).mulVec h) := by
  sorry

/-- `cor:universal-sandwich`: the inverse-Lipschitz bound with `tan η / 3` in place of `κ*_{f,Z}(η)`. -/
theorem universal_inverse_lipschitz (F : LooplessBAP n) (η : ℝ) (hη : 0 < η)
    (lam : ℝ) (hlam : IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian F) ∧ 0 < μ} lam)
    (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (hCm : C ⊆ marginSet F η)
    (θ θ' : Fin n → ℝ) (hθ : θ ∈ C) (hθ' : θ' ∈ C) :
    quotNorm F (θ - θ') ≤
      euclidNorm (necklaceGradient F θ - necklaceGradient F θ') / (Real.tan η / 3 * lam) := by
  sorry

/-- The triangle's graph Laplacian has smallest positive eigenvalue `3`. -/
theorem triangle_lam :
    IsLeast {μ : ℝ | μ ∈ spectrum ℝ (graphLaplacian triangleBAP) ∧ 0 < μ} 3 := by
  sorry

/-- `cor:universal-sandwich`, attainment: on the triangle both constants are attained at one point of the margin
region, so the condition-number bound `3 cot² η` is attained too. -/
theorem triangle_sandwich_attained (η : ℝ) (hη : 0 < η) (hη3 : η < Real.pi / 3) :
    ∃ θ ∈ marginSet triangleBAP η, ∃ h₁ h₂ : Fin 3 → ℝ,
      0 < dotProduct h₁ ((graphLaplacian triangleBAP).mulVec h₁) ∧
      dotProduct h₁ ((hessianMatrix triangleBAP θ).mulVec h₁) =
        Real.tan η / 3 * dotProduct h₁ ((graphLaplacian triangleBAP).mulVec h₁) ∧
      0 < dotProduct h₂ ((graphLaplacian triangleBAP).mulVec h₂) ∧
      dotProduct h₂ ((hessianMatrix triangleBAP θ).mulVec h₂) =
        Real.cot η * dotProduct h₂ ((graphLaplacian triangleBAP).mulVec h₂) := by
  sorry

/-- `rem:inverse-exact`: on the triangle the bound `cot η = 1 / ((tan η / 3) · 3)` cannot be lowered. -/
theorem triangle_inverse_lipschitz_exact (η : ℝ) (hη : 0 < η) (hη3 : η < Real.pi / 3)
    (c : ℝ) (hc : c < Real.cot η) :
    ∃ θ ∈ marginSet triangleBAP η, ∃ θ' ∈ marginSet triangleBAP η,
      c * euclidNorm (necklaceGradient triangleBAP θ - necklaceGradient triangleBAP θ') <
        quotNorm triangleBAP (θ - θ') := by
  sorry

/-- `prop:inverse-order`, the pair: fixed quotient distance, explicit gradient distance. -/
theorem triangle_inverse_order_pair (ε : ℝ) (hε : 0 < ε) (hε6 : ε ≤ Real.pi / 6) :
    (![0, ε, Real.pi / 3 + ε] : Fin 3 → ℝ) ∈ marginSet triangleBAP ε ∧
    (![0, ε, 2 * Real.pi / 3 + ε] : Fin 3 → ℝ) ∈ marginSet triangleBAP ε ∧
    quotNorm triangleBAP (![0, ε, Real.pi / 3 + ε] - ![0, ε, 2 * Real.pi / 3 + ε]) =
      Real.pi / 3 * Real.sqrt (2 / 3) ∧
    euclidNorm (necklaceGradient triangleBAP ![0, ε, Real.pi / 3 + ε] -
        necklaceGradient triangleBAP ![0, ε, 2 * Real.pi / 3 + ε]) =
      Real.sqrt 2 * Real.log (Real.sin (Real.pi / 3 + ε) / Real.sin (Real.pi / 3 - ε)) := by
  sorry

/-- `prop:inverse-order`: the inverse of the quotient gradient is not uniformly continuous on the gradient image of
the chamber. -/
theorem triangle_not_uniformly_continuous :
    ∃ D > 0, ∀ ε > 0, ∃ θ θ' : Fin 3 → ℝ, Admissible triangleBAP θ ∧ Admissible triangleBAP θ' ∧
      euclidNorm (necklaceGradient triangleBAP θ - necklaceGradient triangleBAP θ') < ε ∧
      D ≤ quotNorm triangleBAP (θ - θ') := by
  sorry

end Conj43
