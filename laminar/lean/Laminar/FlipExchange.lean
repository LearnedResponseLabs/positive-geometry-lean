/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipDefs

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}

theorem delta_exchange (X : Config n 2) (z : Fin 2 → ℝ) (a b c d : Fin n) :
    delta X z a c * delta X z b d = delta X z a b * delta X z c d + delta X z a d * delta X z b c := by
  unfold delta
  ring

theorem delta3_exchange (X : Config n 3) (z : Fin 3 → ℝ) (g a b f₁ f₂ : Fin n) :
    delta3 X z g f₁ f₂ * delta3 X z g a b =
      delta3 X z g a f₁ * delta3 X z g b f₂ - delta3 X z g a f₂ * delta3 X z g b f₁ := by
  simp [delta3, Matrix.det_fin_three]
  ring

end Laminar
