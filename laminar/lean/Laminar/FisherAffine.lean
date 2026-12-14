/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs
import Laminar.FormsAffine

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

theorem bary_affine (y : Fin 4 → Fin 3 → ℝ) (A : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i : Fin 4) :
    bary (fun j => A (y j)) (A x) i = bary y x i := by
  have he : Function.update (A ∘ y) i (A x) = A ∘ Function.update y i x := by
    funext j
    by_cases h : j = i <;> simp [h, Function.comp_def]
  have ha : LinearMap.det A.linear.toLinearMap ≠ 0 := isUnit_iff_ne_zero.mp (by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    exact A.linear.isUnit_det _ _)
  change (homog (Function.update (A ∘ y) i (A x))).det / (homog (A ∘ y)).det = _
  rw [he, forms_affine_det, forms_affine_det]
  exact mul_div_mul_right _ _ ha

theorem areaShares_not_affine :
    (∀ i : Fin 4, i ≠ 0 →
        faceArea FisherFixtures.cornerTet i /
            (faceArea FisherFixtures.cornerTet 1 + faceArea FisherFixtures.cornerTet 2 +
              faceArea FisherFixtures.cornerTet 3) = 1 / 3) ∧
      faceArea FisherFixtures.stretchedTet 1 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 1 / 5 ∧
      faceArea FisherFixtures.stretchedTet 2 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 2 / 5 ∧
      faceArea FisherFixtures.stretchedTet 3 /
          (faceArea FisherFixtures.stretchedTet 1 + faceArea FisherFixtures.stretchedTet 2 +
            faceArea FisherFixtures.stretchedTet 3) = 2 / 5 := by
  have h1 : ∀ i : Fin 4, i ≠ 0 → faceArea FisherFixtures.cornerTet i = 1 / 2 := by
    intro i hi
    fin_cases i <;> norm_num [faceArea, triArea, FisherFixtures.cornerTet,
      Fin.sum_univ_succ, crossProduct, Fin.succAbove, Fin.reduceFinMk, Fin.lt_def, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] at *
  have h2 : faceArea FisherFixtures.stretchedTet 1 = 1 / 2 ∧
      faceArea FisherFixtures.stretchedTet 2 = 1 ∧ faceArea FisherFixtures.stretchedTet 3 = 1 := by
    norm_num [faceArea, triArea, FisherFixtures.stretchedTet, Fin.sum_univ_succ,
      crossProduct, Fin.succAbove, Fin.reduceFinMk, Fin.lt_def, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  simp only [h1 1 (by decide), h1 2 (by decide), h1 3 (by decide), h2.1, h2.2.1, h2.2.2]
  constructor
  · intro i hi
    rw [h1 i hi]
    norm_num
  · norm_num

end Laminar
