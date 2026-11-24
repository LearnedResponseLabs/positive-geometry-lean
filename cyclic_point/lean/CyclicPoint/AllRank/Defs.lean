/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer5 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
def oddRootPoly {q : ℕ} (d : Fin q → ℝ) : Polynomial ℝ :=
  ∑ h ∈ Finset.range q, if h % 2 = 0 then
    Polynomial.C ((-1 : ℝ)^(h/2) * (esymm d (h+1) / esymm d 1)) * Polynomial.X^((q-1-h)/2) else 0
def theta {q : ℕ} (d : Fin q → ℝ) (x : ℝ) : ℝ := ∑ b, Real.arctan (d b / x)

end CyclicPoint.AllRank
