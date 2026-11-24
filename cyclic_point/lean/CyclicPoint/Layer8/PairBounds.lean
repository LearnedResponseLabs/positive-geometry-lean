/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
import CyclicPoint.Layer6.PairAlgebra
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma frame_column_norm {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (hU : Orthonormal U) (c : Fin r) : dotProduct (fun i => U i c) (fun i => U i c) = 1 := by
  have h := congrFun (congrFun hU c) c
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h

lemma normal_pair_bound {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℕ → ℝ) (hU : Orthonormal U) (heig : A*U = U*pairBlock n σ)
    (s : ℝ) (hbound : ∀ z, dotProduct (A.mulVec z) (A.mulVec z) ≤ s^2 * dotProduct z z)
    (a : ℕ) (ha : a < n/2) : σ a ^ 2 ≤ s^2 := by
  let c : Fin n := ⟨2*a,by omega⟩
  let d : Fin n := ⟨2*a+1,by omega⟩
  have he : A.mulVec (fun i => U i c) = (-σ a) • (fun i => U i d) := by
    funext i
    have h := congrFun (congrFun heig i) c
    rw [Layer6.pair_mul_even U σ i c (by dsimp [c]; omega) (by dsimp [c]; omega)] at h
    simpa [c,d,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mulVec,dotProduct] using h
  have h := hbound (fun i => U i c)
  rw [he, smul_dotProduct, dotProduct_smul, frame_column_norm U hU c,
    frame_column_norm U hU d] at h
  simpa [smul_eq_mul,pow_two] using h

end CyclicPoint.Layer8
