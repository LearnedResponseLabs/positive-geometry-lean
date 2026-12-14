/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsBasic
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

def formsAffineMatrix (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 (A 0))
    (fun i => Fin.cons 0 (fun j => LinearMap.toMatrix' A.linear.toLinearMap j i)))

lemma forms_affine_matrix_det (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) :
    (formsAffineMatrix A).det = LinearMap.det A.linear.toLinearMap := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [formsAffineMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, pow_zero,
    Fin.val_zero, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  change (LinearMap.toMatrix' A.linear.toLinearMap).transpose.det = _
  rw [Matrix.det_transpose, LinearMap.det_toMatrix']

lemma forms_homog_affine (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) (y : Fin (k + 1) → Fin k → ℝ) :
    homog (A ∘ y) = homog y * formsAffineMatrix A := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [homog, Matrix.mul_apply, formsAffineMatrix, Fin.sum_univ_succ]
  · have ha : A (y i) = A.linear (y i) + A 0 := by
      simpa using A.map_vadd (0 : Fin k → ℝ) (y i)
    have hm := congrFun (LinearMap.toMatrix'_mulVec A.linear.toLinearMap (y i)) j
    simp only [Matrix.mulVec, dotProduct] at hm
    simp only [homog, Matrix.of_apply, Fin.cons_succ, Function.comp_apply,
      Matrix.mul_apply, formsAffineMatrix, Fin.sum_univ_succ, Fin.cons_zero,
      one_mul, Fin.cons_succ]
    rw [ha]
    change (A.linear (y i)) j + (A 0) j = (A 0) j + ∑ a, y i a * LinearMap.toMatrix' A.linear.toLinearMap j a
    calc
      _ = (∑ a, LinearMap.toMatrix' A.linear.toLinearMap j a * y i a) + (A 0) j :=
        congrArg (fun z : ℝ => z + (A 0) j) hm.symm
      _ = _ := by simp [mul_comm, add_comm]

lemma forms_affine_det (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) (y : Fin (k + 1) → Fin k → ℝ) :
    (homog (A ∘ y)).det = (homog y).det * LinearMap.det A.linear.toLinearMap := by
  rw [forms_homog_affine, Matrix.det_mul, forms_affine_matrix_det]

theorem simplexForm_affine (y : Fin (k + 1) → Fin k → ℝ) (x : Fin k → ℝ)
    (A : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ)) :
    simplexForm (A ∘ y) (A x) = simplexForm y x / |LinearMap.det A.linear.toLinearMap| := by
  have he (i) : Function.update (A ∘ y) i (A x) = A ∘ Function.update y i x := by
    funext j
    by_cases h : j = i <;> simp [h, Function.comp_def]
  have ha : LinearMap.det A.linear.toLinearMap ≠ 0 := isUnit_iff_ne_zero.mp (by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin k))]
    exact A.linear.isUnit_det _ _)
  unfold simplexForm
  simp_rw [he, forms_affine_det]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul, mul_pow]
  by_cases hd : (homog y).det = 0
  · simp [hd]
  by_cases hp : (∏ i, (homog (Function.update y i x)).det) = 0
  · simp [hp]
  field_simp
end Laminar
