/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FiberDensityInverse
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

/-- A planar projective map, written on the region where its affine denominator is nonzero. -/
def fiberDensity_projective (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c s : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (c-s*x 0)⁻¹ • (A *ᵥ x+b)

/-- Its derivative, including the rank-one contribution of the denominator. -/
def fiberDensity_projectiveDeriv (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c s : ℝ)
    (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (c-s*x 0)⁻¹ • (Matrix.toLin' A).toContinuousLinearMap +
    (-( (c-s*x 0)^2)⁻¹ • (-s • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ))).smulRight (A *ᵥ x+b)

lemma fiberDensity_projective_hasFDerivAt (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (c s : ℝ) (x : Fin 2 → ℝ) (hd : c-s*x 0 ≠ 0) :
    HasFDerivAt (fiberDensity_projective A b c s) (fiberDensity_projectiveDeriv A b c s x) x := by
  have hD : HasFDerivAt (fun z : Fin 2 → ℝ => c-s*z 0)
      (-s • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) x := by
    convert! ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul s).const_sub c using 1 <;> module
  have hI := (hasDerivAt_inv hd).comp_hasFDerivAt x hD
  have hN := ((Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt (x := x)).add_const b
  exact hI.smul hN

lemma fiberDensity_projective_det (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (c s : ℝ) (x : Fin 2 → ℝ) (hd : c-s*x 0 ≠ 0) :
    (fiberDensity_projectiveDeriv A b c s x).det =
      (c*A.det + s*(b 0*A 1 1-A 0 1*b 1)) / (c-s*x 0)^3 := by
  let d := c-s*x 0
  have hd' : d ≠ 0 := hd
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun l n =>
    d⁻¹*A l n + ((d^2)⁻¹*s*(if n = 0 then 1 else 0))*(A *ᵥ x+b) l
  have he : (fiberDensity_projectiveDeriv A b c s x).toLinearMap = Matrix.toLin' M := by
    apply LinearMap.ext
    intro v
    funext l
    change (c-s*x 0)⁻¹*(A *ᵥ v) l +
      (-((c-s*x 0)^2)⁻¹ * (-s*v 0))*(A *ᵥ x+b) l = (M *ᵥ v) l
    simp only [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      ite_true, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  change LinearMap.det (fiberDensity_projectiveDeriv A b c s x).toLinearMap =
    (c*A.det+s*(b 0*A 1 1-A 0 1*b 1))/d^3
  rw [he, LinearMap.det_toLin']
  rw [Matrix.det_fin_two M, Matrix.det_fin_two A]
  simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    ite_true, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  field_simp [hd']
  dsimp [d]
  ring

/-- Numerator matrix for the inverse exit map. -/
def fiberDensity_inverseMatrix (w : Fin 4 → ℝ) (j k : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun l n => if n = 0 then w l.castSucc.succ - (if l.castSucc.succ = k then w 0 else 0)
    else if l.castSucc.succ = j then w 0 else if l.castSucc.succ = k then -w 0 else 0

def fiberDensity_inverseOffset (w : Fin 4 → ℝ) (k : Fin 4) : Fin 2 → ℝ :=
  fun l => if l.castSucc.succ = k then w 0 else 0

lemma fiberDensity_inverse_projective (w : Fin 4 → ℝ) (j k : Fin 4)
    (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    fiberDensity_inverse w j k = fiberDensity_projective
      (fiberDensity_inverseMatrix w j k) (fiberDensity_inverseOffset w k) (w 0) (∑ n, orientW w n) := by
  ext x l
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [fiberDensity_inverse, fiberDensity_inverseCoords, fiberDensity_sinkCoords,
      fiberDensity_projective, fiberDensity_inverseMatrix, fiberDensity_inverseOffset,
      orientW, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    <;> ring

end Laminar
