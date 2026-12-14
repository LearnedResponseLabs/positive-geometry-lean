/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsPerm
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_homog_update (y : Fin (k + 1) → Fin k → ℝ) (i : Fin (k + 1)) (x : Fin k → ℝ) :
    homog (Function.update y i x) = (homog y).updateRow i (Fin.cons 1 x) := by
  ext j l
  by_cases h : j = i
  · subst j; simp [homog]
  · simp [homog, Matrix.updateRow_apply, h]

lemma forms_row_affine (y : Fin (k + 1) → Fin k → ℝ) (μ : Fin (k + 1) → ℝ)
    (hμ : ∑ i, μ i = 1) :
    Fin.cons 1 (∑ i, μ i • y i) = ∑ i, μ i • (homog y) i := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa [homog] using hμ.symm
  · simp [homog]

lemma forms_det_affine (y : Fin (k + 1) → Fin k → ℝ) (μ : Fin (k + 1) → ℝ)
    (hμ : ∑ i, μ i = 1) (i : Fin (k + 1)) :
    (homog (Function.update y i (∑ j, μ j • y j))).det = μ i * (homog y).det := by
  rw [forms_homog_update, forms_row_affine y μ hμ, Matrix.det_updateRow_sum]
  rfl

lemma forms_update_snoc_last (F : Fin k → Fin k → ℝ) (a x : Fin k → ℝ) :
    Function.update (Fin.snoc (α := fun _ => Fin k → ℝ) F a) (Fin.last k) x =
      Fin.snoc (α := fun _ => Fin k → ℝ) F x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

lemma forms_det_face (F : Fin k → Fin k → ℝ) (a : Fin k → ℝ) (μ : Fin k → ℝ)
    (hμ : ∑ i, μ i = 1) (i : Fin k) :
    (homog (Function.update (Fin.snoc (α := fun _ => Fin k → ℝ) F a) i.castSucc (∑ j, μ j • F j))).det =
      μ i * (homog (Fin.snoc (α := fun _ => Fin k → ℝ) F a)).det := by
  have hs : ∑ j, (Fin.snoc (α := fun _ => ℝ) μ 0) j = 1 := by simpa [Fin.sum_univ_castSucc] using hμ
  have hx : ∑ j, (Fin.snoc (α := fun _ => ℝ) μ 0) j • (Fin.snoc (α := fun _ => Fin k → ℝ) F a) j = ∑ j, μ j • F j := by
    simp [Fin.sum_univ_castSucc]
  simpa [hx] using forms_det_affine (Fin.snoc (α := fun _ => Fin k → ℝ) F a) (Fin.snoc (α := fun _ => ℝ) μ 0) hs i.castSucc
end Laminar
