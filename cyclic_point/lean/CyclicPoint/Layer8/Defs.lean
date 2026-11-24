/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5
import Mathlib.Analysis.Matrix.Spectrum
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra
namespace CyclicPoint.Layer8
/-- Evaluation of a k-form with subset coefficients α on the k-vector of the rows of Z. -/
def formEval {N k : ℕ} (α : Bases N k → ℝ) (Z : Matrix (Fin k) (Fin N) ℝ) : ℝ :=
  ∑ I, α I * plucker Z I
/-- `c` is the comass of α: the sharp bound on unit decomposable k-vectors, attained. -/
def IsComass {N k : ℕ} (α : Bases N k → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ (∀ Z : Matrix (Fin k) (Fin N) ℝ, (formEval α Z)^2 ≤ c^2 * (Z * Z.transpose).det) ∧
  ∃ Z : Matrix (Fin k) (Fin N) ℝ, FullRowRank Z ∧ (formEval α Z)^2 = c^2 * (Z * Z.transpose).det
/-- The plane of `Z` attains the value `c` of α. -/
def Attains {N k : ℕ} (α : Bases N k → ℝ) (c : ℝ) (Z : Matrix (Fin k) (Fin N) ℝ) : Prop :=
  FullRowRank Z ∧ (formEval α Z)^2 = c^2 * (Z * Z.transpose).det
/-- Θ^m/m! for the two-form with skew matrix A: the coefficient on a 2m-subset is the Pfaffian of A there. -/
def powerForm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : Bases N (2*m) → ℝ :=
  fun I => pf (A.submatrix (TP.index I) (TP.index I))
/-- Real normal form of a skew matrix: orthonormal pair basis, pair values nonnegative and nonincreasing. -/
def SkewNormalForm {N : ℕ} (A U : Matrix (Fin N) (Fin N) ℝ) (σ : ℕ → ℝ) : Prop :=
  Orthonormal U ∧ A * U = U * pairBlock N σ ∧
  (∀ a, a < N / 2 → 0 ≤ σ a) ∧ (∀ a b, a ≤ b → b < N / 2 → σ b ≤ σ a)
/-- The j-th largest eigenvalue (zero-indexed) of a Hermitian matrix on `Fin N`; zero past the end. -/
def topEig {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (j : ℕ) : ℝ :=
  if h : j < N then hH.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm ⟨j, h⟩) else 0
end CyclicPoint.Layer8
