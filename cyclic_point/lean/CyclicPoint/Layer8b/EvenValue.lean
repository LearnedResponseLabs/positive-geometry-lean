/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8b.Exterior
import CyclicPoint.Layer6.EvenOrtho
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3 PG.LinearAlgebra CyclicPoint.Layer8
namespace CyclicPoint.Layer8b
variable {m : ℕ}

lemma sign_normal (n : ℕ) :
    SkewNormalForm (signMatrix n) (Layer6.evenFourier n) (Layer6.evenPairs n) := by
  have hM : weightedSign (Layer6.ones n) = signMatrix n := by
    ext i j
    simp [weightedSign,Matrix.diagonal_mul,Matrix.mul_diagonal,Layer6.ones]
  refine ⟨Layer6.evenFourier_orthonormal n, ?_, ?_, ?_⟩
  · simpa only [hM] using Layer6.evenFourier_eigen n
  · intro a ha
    exact ((Layer6.evenPairs_order n).1 a ha).le
  · intro a b hab hb
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact ((Layer6.evenPairs_order n).2 a b hab hb).le

theorem comass_allOnes_even (n : ℕ) (hm : 2*m ≤ n) :
    IsComass (allOnes n (2*m))
      (∏ r ∈ Finset.range m, Real.cot ((2 * (r : ℝ) + 1) * Real.pi / (2 * n))) := by
  rw [allOnes_even_eq]
  exact (wirtinger_value _ (Layer4.signMatrix_isAlt n).1 _ _ (sign_normal n) hm).1

end CyclicPoint.Layer8b
