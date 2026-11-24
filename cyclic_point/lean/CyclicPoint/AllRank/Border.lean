/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3 CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {q : ℕ}

lemma cofactor_eq_adjugate (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (v u : Fin (q+1) → ℝ) :
    Layer1.cofactor B v u = dotProduct u (B.adjugate.mulVec v) := by
  classical
  simp only [Layer1.cofactor, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma cofactor_eigen (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (s : Fin (q+1) → ℝ) (x : ℝ) (he : B.mulVec s = x • s) :
    x * Layer1.cofactor B s s = Layer1.normSq s * B.det := by
  have h := congrArg B.adjugate.mulVec he
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have hh := congrArg (dotProduct s) h
  rw [dotProduct_smul, dotProduct_smul] at hh
  rw [cofactor_eq_adjugate]
  change x * dotProduct s (B.adjugate.mulVec s) = dotProduct s s * B.det
  simpa [smul_eq_mul, mul_comm] using hh.symm

lemma border_projection_char (M : Matrix (Fin q) (Fin q) ℝ)
    (s : Fin q → ℝ) (x : ℝ) :
    (Layer1.starBorder (Matrix.scalar (Fin q) x - Layer1.projection s * M * Layer1.projection s) s s).det =
      (Layer1.starBorder (Matrix.scalar (Fin q) x - M) s s).det := by
  let B := Matrix.scalar (Fin q) x - M
  let w : Fin q → ℝ := fun j => (∑ l, s l * M l j) / Layer1.normSq s
  let z : Fin q → ℝ := fun i => (∑ l, (Layer1.projection s * M) i l * s l) / Layer1.normSq s
  have hm : Matrix.scalar (Fin q) x - Layer1.projection s * M * Layer1.projection s =
      fun i j => B i j + s i * w j + z i * s j := by
    ext i j
    simp only [Matrix.sub_apply]
    rw [Layer1.projectionRight, Layer1.projectionLeft]
    dsimp [B, w, z]
    ring
  rw [hm]
  exact (Layer1.borderAddRow (fun i j => B i j + s i * w j) s s z).trans
    (Layer1.borderAddCol B s s w)

lemma compressed_cofactor (s : Fin (q+1) → ℝ) (x : ℝ) :
    x * Layer1.cofactor (Matrix.scalar (Fin (q+1)) x - weightedSign s) s s =
      Layer1.normSq s * (compressed s).charpoly.eval x := by
  have he : (Matrix.scalar (Fin (q+1)) x - compressed s).mulVec s = x • s := by
    rw [Matrix.sub_mulVec, compressed_kills, sub_zero]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar, Matrix.diagonal, Pi.smul_apply]
  have h := cofactor_eigen _ s x he
  rw [← Layer1.borderCofactor, compressed, border_projection_char, Layer1.borderCofactor] at h
  simpa [Matrix.eval_charpoly, compressed] using h
end CyclicPoint.AllRank
