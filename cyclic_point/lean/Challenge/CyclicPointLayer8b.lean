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

/-- **Reduction to comass, identity:** `Part(X) · det(X Xᵀ) = Φ_k(X)²`, for every `X`. -/
theorem part_mul_gram {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) :
    part X * (X * X.transpose).det = (formEval (allOnes n k) X)^2 := by
  sorry

/-- **Reduction to comass:** participation is at most the squared comass of Φ_k ... -/
theorem part_le_sq_comass {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) : part X ≤ c^2 := by
  sorry

/-- ... with equality exactly on the planes that attain it. -/
theorem part_eq_sq_comass_iff {n k : ℕ} (c : ℝ) (hc : IsComass (allOnes n k) c)
    (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    part X = c^2 ↔ Attains (allOnes n k) c X := by
  sorry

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

/-- **Restriction, evaluation:** the restricted form evaluates as the form on the image plane (any `S`). -/
theorem pullback_eval {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (Y : Matrix (Fin k) (Fin d) ℝ) :
    formEval (pullback α S) Y = formEval α (Y * S.transpose) := by
  sorry

/-- **Restriction replaces Θ by Θ|_V:** the restricted power form is the power form of `Sᵀ A S`. -/
theorem pullback_powerForm (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.transpose = -A)
    (S : Matrix (Fin N) (Fin d) ℝ) :
    pullback (powerForm A m) S = powerForm (S.transpose * A * S) m := by
  sorry

/-- **Restriction preserves equality:** for an orthonormal frame `S`, a plane attains the restricted form's
value exactly when its image attains the form's. -/
theorem pullback_attains {k : ℕ} (α : Bases N k → ℝ) (S : Matrix (Fin N) (Fin d) ℝ)
    (hS : S.transpose * S = 1) (c : ℝ) (Y : Matrix (Fin k) (Fin d) ℝ) :
    Attains (pullback α S) c Y ↔ Attains α c (Y * S.transpose) := by
  sorry
end CyclicPoint.Layer8b
