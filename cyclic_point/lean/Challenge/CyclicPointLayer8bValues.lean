/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Defs
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {N d m : ℕ}
/-- **Exterior identity, even rank:** `Φ_{2m} = Ω^m/m!` for the sign-kernel two-form `Ω = Σ_{i<j} eᵢ ∧ eⱼ`. -/
theorem allOnes_even_eq (n : ℕ) : allOnes n (2*m) = powerForm (signMatrix n) m := by
  sorry

/-- **Exterior identity, odd rank:** `Φ_{2m+1} = η ∧ Ω^m/m!`, with `η = Σᵢ eᵢ`. -/
theorem allOnes_odd_eq (n : ℕ) :
    allOnes n (2*m+1) = wedgeOne (fun _ => (1 : ℝ)) (powerForm (signMatrix n) m) := by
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
end CyclicPoint.Layer8b
