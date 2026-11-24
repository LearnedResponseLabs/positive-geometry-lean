/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}
/-- Laplace evaluation: `(η ∧ α)(z₀, …, z_d) = Σ_i (−1)^i η(z_i) α(z₀, …, ẑ_i, …, z_d)`. -/
theorem wedgeOne_eval (η : Fin N → ℝ) (α : Bases N d → ℝ) (Z : Matrix (Fin (d+1)) (Fin N) ℝ) :
    formEval (wedgeOne η α) Z =
      ∑ i : Fin (d+1), (-1 : ℝ) ^ (i : ℕ) * (Z i ⬝ᵥ η) * formEval α (Z.submatrix i.succAbove id) := by
  sorry

/-- **PP-3b, value:** wedging with a unit line keeps the comass of a form on its complement. -/
theorem wedge_line_comass (u : Fin N → ℝ) (hu : u ⬝ᵥ u = 1) (α : Bases N d → ℝ) (hα : OnPerp u α)
    (c : ℝ) (hc : IsComassPerp u α c) : IsComass (wedgeOne u α) c := by
  sorry

/-- **PP-3b, equality:** for `α ≠ 0`, a plane attains the comass of `u ∧ α` exactly when it is the line
`ℝu` plus a plane inside `u⊥` that attains the comass of `α` there. -/
theorem wedge_line_rigid (u : Fin N → ℝ) (hu : u ⬝ᵥ u = 1) (α : Bases N d → ℝ) (hα : OnPerp u α)
    (hα0 : α ≠ 0) (c : ℝ) (hc : IsComassPerp u α c) (Z : Matrix (Fin (d+1)) (Fin N) ℝ) :
    Attains (wedgeOne u α) c Z ↔
      ∃ Z' : Matrix (Fin d) (Fin N) ℝ, Z'.mulVec u = 0 ∧ Attains α c Z' ∧
        SamePlane Z (Matrix.of (Fin.cons u fun i => Z' i)) := by
  sorry

/-- **PP-3b, scaled:** for a nonzero one-form `η`, `‖η ∧ α‖ = ‖η‖ ‖α‖_{η⊥}`. -/
theorem wedge_eta_comass (η : Fin N → ℝ) (hη : η ≠ 0) (α : Bases N d → ℝ)
    (hα : OnPerp ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η) α) (c : ℝ) (hc : IsComassPerp η α c) :
    IsComass (wedgeOne η α) (Real.sqrt (η ⬝ᵥ η) * c) := by
  sorry

/-- **η ∧ Θ^m = η ∧ Θ_{η⊥}^m:** only the part of the two-form on `η⊥` survives the wedge with `η`. -/
theorem wedge_powerForm_perp (η : Fin N → ℝ) (hη : η ≠ 0) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.transpose = -A) :
    wedgeOne η (powerForm A m) =
      wedgeOne η (powerForm (perpProj ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η) * A *
        perpProj ((Real.sqrt (η ⬝ᵥ η))⁻¹ • η)) m) := by
  sorry
end CyclicPoint.Layer8b
