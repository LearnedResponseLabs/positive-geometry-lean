/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.SkewPair
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma extend_real_pair {n : ℕ} (x y : Fin (n+2) → ℝ)
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) (hxy : dotProduct x y = 0) :
    ∃ U : Matrix (Fin (n+2)) (Fin (n+2)) ℝ, Orthonormal U ∧
      (fun i => U i 0) = x ∧ (fun i => U i 1) = y := by
  classical
  let v : Fin (n+2) → EuclideanSpace ℝ (Fin (n+2)) :=
    fun i => WithLp.toLp 2 (if i=0 then x else y)
  let s : Set (Fin (n+2)) := {0,1}
  have ho : _root_.Orthonormal ℝ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hi' : i=0 ∨ i=1 := by simpa [s] using hi
    have hj' : j=0 ∨ j=1 := by simpa [s] using hj
    simp only [Set.restrict_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp [v, Set.restrict_apply, EuclideanSpace.inner_eq_star_dotProduct,
        hx, hy, hxy, dotProduct_comm y x]
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin (n+2)) (Fin (n+2)) ℝ := fun i j => b j i
  refine ⟨U,?_,?_,?_⟩
  · change U.transpose * U = 1
    ext i j
    change (∑ a, U a i * U a j) = if i=j then 1 else 0
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · have h := hb 0 (by simp [s])
    simpa [U, v] using congrArg (fun z : EuclideanSpace ℝ (Fin (n+2)) => (z : Fin (n+2) → ℝ)) h
  · have h := hb 1 (by simp [s])
    simpa [U, v] using congrArg (fun z : EuclideanSpace ℝ (Fin (n+2)) => (z : Fin (n+2) → ℝ)) h

end CyclicPoint.Layer8
