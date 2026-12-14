/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsTiles
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

def formsHomogQ (y : Fin (k + 1) → Fin k → ℚ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  Matrix.of fun i => Fin.cons 1 (y i)

def formsSimplexQ (y : Fin (k + 1) → Fin k → ℚ) (x : Fin k → ℚ) : ℚ :=
  (formsHomogQ y).det ^ (k + 1) / (|(formsHomogQ y).det| * ∏ i, (formsHomogQ (Function.update y i x)).det)

lemma forms_homog_cast (y : Fin (k + 1) → Fin k → ℚ) :
    homog (fun i j => (y i j : ℝ)) = (formsHomogQ y).map (Rat.castHom ℝ) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [homog, formsHomogQ]

lemma forms_det_cast (y : Fin (k + 1) → Fin k → ℚ) :
    (homog (fun i j => (y i j : ℝ))).det = ((formsHomogQ y).det : ℝ) := by
  rw [forms_homog_cast]
  exact ((Rat.castHom ℝ).map_det (formsHomogQ y)).symm

lemma forms_update_cast (y : Fin (k + 1) → Fin k → ℚ) (x : Fin k → ℚ) (i : Fin (k + 1)) :
    Function.update (fun a b => (y a b : ℝ)) i (fun b => (x b : ℝ)) =
      fun a b => ((Function.update y i x) a b : ℝ) := by
  funext a b
  by_cases h : a = i <;> simp [h]

lemma forms_simplex_cast (y : Fin (k + 1) → Fin k → ℚ) (x : Fin k → ℚ) :
    simplexForm (fun i j => (y i j : ℝ)) (fun j => (x j : ℝ)) = (formsSimplexQ y x : ℝ) := by
  unfold simplexForm formsSimplexQ
  simp_rw [forms_update_cast, forms_det_cast]
  push_cast
  rfl

def formsSignedQ (y : Fin (k + 1) → Fin k → ℚ) (x : Fin k → ℚ) : ℚ :=
  (formsHomogQ y).det ^ k / ∏ i, (formsHomogQ (Function.update y i x)).det

lemma forms_signed_cast (y : Fin (k + 1) → Fin k → ℚ) (x : Fin k → ℚ) :
    signedForm (fun i j => (y i j : ℝ)) (fun j => (x j : ℝ)) = (formsSignedQ y x : ℝ) := by
  unfold signedForm formsSignedQ
  simp_rw [forms_update_cast, forms_det_cast]
  push_cast
  rfl

lemma forms_snoc_cast (F : Fin k → Fin k → ℚ) (a : Fin k → ℚ) :
    Fin.snoc (α := fun _ => Fin k → ℝ) (fun i j => (F i j : ℝ)) (fun j => (a j : ℝ)) =
      fun i j => ((Fin.snoc (α := fun _ => Fin k → ℚ) F a) i j : ℝ) := by
  ext i j
  refine Fin.lastCases ?_ (fun l => ?_) i <;> simp

lemma forms_generic_cast {n : ℕ} (X : Fin n → Fin k → ℚ) (x : Fin k → ℚ)
    (h : ∀ s : Fin k → Fin n, Function.Injective s →
      (formsHomogQ (Fin.snoc (α := fun _ => Fin k → ℚ) (X ∘ s) x)).det ≠ 0) :
    Generic (fun i j => (X i j : ℝ)) (fun j => (x j : ℝ)) := by
  intro s hs
  change (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (fun i j => ((X ∘ s) i j : ℝ)) _)).det ≠ 0
  rw [forms_snoc_cast, forms_det_cast]
  exact Rat.cast_ne_zero.mpr (h s hs)

lemma forms_gp_cast {n : ℕ} (X : Fin n → Fin k → ℚ) (hn : k + 1 ≤ n)
    (h : ∀ s : Fin (k + 1) → Fin n, Function.Injective s → (formsHomogQ (X ∘ s)).det ≠ 0) :
    GeneralPosition (fun i j => (X i j : ℝ)) := by
  apply (generalPosition_iff_orient_ne_zero hn _).mpr
  intro s hs
  change (homog (fun i j => ((X ∘ s) i j : ℝ))).det ≠ 0
  rw [forms_det_cast]
  exact Rat.cast_ne_zero.mpr (h s hs)

def formsResidueQ (F : Fin k → Fin k → ℚ) (a x : Fin k → ℚ) : ℚ :=
  (formsHomogQ (Fin.snoc (α := fun _ => Fin k → ℚ) F a)).det ^ (k + 1) /
    (|(formsHomogQ (Fin.snoc (α := fun _ => Fin k → ℚ) F a)).det| *
      ∏ i : Fin k, (formsHomogQ (Function.update (Fin.snoc (α := fun _ => Fin k → ℚ) F a) i.castSucc x)).det)

lemma forms_residue_cast (F : Fin k → Fin k → ℚ) (a x : Fin k → ℚ) :
    residueFn (fun i j => (F i j : ℝ)) (fun j => (a j : ℝ)) (fun j => (x j : ℝ)) =
      (formsResidueQ F a x : ℝ) := by
  unfold residueFn formsResidueQ
  simp_rw [forms_snoc_cast, forms_update_cast, forms_det_cast]
  push_cast
  rfl
end Laminar
