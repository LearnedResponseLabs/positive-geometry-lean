/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}
/-- **PP-3b, equality:** for `α ≠ 0`, a plane attains the comass of `u ∧ α` exactly when it is the line
`ℝu` plus a plane inside `u⊥` that attains the comass of `α` there. -/
theorem wedge_line_rigid (u : Fin N → ℝ) (hu : u ⬝ᵥ u = 1) (α : Bases N d → ℝ) (hα : OnPerp u α)
    (hα0 : α ≠ 0) (c : ℝ) (hc : IsComassPerp u α c) (Z : Matrix (Fin (d+1)) (Fin N) ℝ) :
    Attains (wedgeOne u α) c Z ↔
      ∃ Z' : Matrix (Fin d) (Fin N) ℝ, Z'.mulVec u = 0 ∧ Attains α c Z' ∧
        SamePlane Z (Matrix.of (Fin.cons u fun i => Z' i)) := by
  sorry

/-- **Comass of Φ_k, even rank:** `‖Φ_{2m}‖ = Π_{r=1}^m cot((2r−1)π/(2n))`. -/
theorem comass_allOnes_even (n : ℕ) (hm : 2*m ≤ n) :
    IsComass (allOnes n (2*m))
      (∏ r ∈ Finset.range m, Real.cot ((2 * (r : ℝ) + 1) * Real.pi / (2 * n))) := by
  sorry

/-- **Comass of Φ_k, odd rank:** `‖Φ_{2m+1}‖ = √n Π_{r=1}^m cot(rπ/n)`. -/
theorem comass_allOnes_odd (n : ℕ) (hm : 2*m+1 ≤ n) :
    IsComass (allOnes n (2*m+1))
      (Real.sqrt n * ∏ r ∈ Finset.range m, Real.cot (((r : ℝ) + 1) * Real.pi / n)) := by
  sorry

/-- **Restriction preserves equality:** for an orthonormal frame `S`, a plane attains the restricted form's
value exactly when its image attains the form's. -/
theorem pullback_attains {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (c : ℝ) (Y : Matrix (Fin k) (Fin d) ℝ) :
    Attains (pullback α S) c Y ↔ Attains α c (Y * S.transpose) := by
  sorry
end CyclicPoint.Layer8b
