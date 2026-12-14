/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistPathBasic
import Laminar.BisectionAffine

noncomputable section
open Classical
open scoped Matrix
namespace Laminar
variable {n : ℕ}

def coexistHomogeneous : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) :=
  AffineMap.pi (Fin.cases (AffineMap.const ℝ _ 1) (fun i => AffineMap.proj i))

@[simp] lemma coexistHomogeneous_apply (x : Fin 3 → ℝ) :
    coexistHomogeneous x = Fin.cons 1 x := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Determinant with one free row, as an affine form on the point in that row. -/
def coexistRowForm (y : Fin 4 → Fin 3 → ℝ) (j : Fin 4) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  ((Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ).toMultilinearMap.toLinearMap
    (homog y) j).toAffineMap.comp coexistHomogeneous

@[simp] lemma coexistRowForm_apply (y : Fin 4 → Fin 3 → ℝ) (j : Fin 4) (z : Fin 3 → ℝ) :
    coexistRowForm y j z = (homog (Function.update y j z)).det := by
  simp [coexistRowForm, MultilinearMap.toLinearMap, forms_homog_update, Matrix.det, Matrix.updateRow]
  rfl

def coexistFaceForm (X : Config n 3) (a b c : Fin n) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  coexistRowForm ![X a, X b, X c, 0] 3

@[simp] lemma coexistFaceForm_apply (X : Config n 3) (a b c d : Fin n) :
    coexistFaceForm X a b c (X d) = orient X ![a,b,c,d] := by
  rw [coexistFaceForm, coexistRowForm_apply]
  congr 2
  funext i
  fin_cases i <;> simp [Function.comp_def]

lemma coexistFaceForm_zero (X : Config n 3) (a b c r : Fin n) (hr : r ∈ ({a,b,c} : Finset (Fin n))) :
    coexistFaceForm X a b c (X r) = 0 := by
  rw [coexistFaceForm_apply]
  apply coexist_orient_noninjective
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hr | hr | hr <;> subst r
  · intro h; have hh := h (show (![a,b,c,a] : Fin 4 → Fin n) 0 = (![a,b,c,a] : Fin 4 → Fin n) 3 by simp); exact (by decide : (0 : Fin 4) ≠ 3) hh
  · intro h; have hh := h (show (![a,b,c,b] : Fin 4 → Fin n) 1 = (![a,b,c,b] : Fin 4 → Fin n) 3 by simp); exact (by decide : (1 : Fin 4) ≠ 3) hh
  · intro h; have hh := h (show (![a,b,c,c] : Fin 4 → Fin n) 2 = (![a,b,c,c] : Fin 4 → Fin n) 3 by simp); exact (by decide : (2 : Fin 4) ≠ 3) hh

/-- Any form vanishing on a labelled facet is proportional to its orientation
form; the scale is determined at any fourth label. -/
lemma coexist_face_proportional (X : Config n 3) (hgp : GeneralPosition X)
    (a b c d : Fin n) (hc : ({a,b,c,d} : Finset (Fin n)).card = 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ r ∈ ({a,b,c} : Finset (Fin n)), g (X r) = 0)
    (hd : g (X d) ≠ 0) :
    coexistFaceForm X a b c = (orient X ![a,b,c,d] / g (X d)) • g := by
  apply AffineMap.ext_on (gp_span X hgp {a,b,c,d} (by omega))
  rintro _ ⟨r, hr, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hr | hr | hr | hr <;> subst r
  · rw [coexistFaceForm_zero X a b c a (by simp)]; simp [hg a (by simp)]
  · rw [coexistFaceForm_zero X a b c b (by simp)]; simp [hg b (by simp)]
  · rw [coexistFaceForm_zero X a b c c (by simp)]; simp [hg c (by simp)]
  · simp [div_mul_cancel₀ _ hd]

lemma coexist_sign_mul_pos {u v : ℝ} (hv : 0 < v) :
    SignType.sign (u * v) = SignType.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [sign_neg (mul_neg_of_neg_of_pos hu hv), sign_neg hu]
  · simp
  · rw [sign_pos (mul_pos hu hv), sign_pos hu]

lemma coexist_face_same_side (X : Config n 3) (hgp : GeneralPosition X)
    (a b c d e : Fin n) (hc : ({a,b,c,d} : Finset (Fin n)).card = 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ r ∈ ({a,b,c} : Finset (Fin n)), g (X r) = 0)
    (hd : 0 < g (X d)) (he : 0 < g (X e)) :
    SignType.sign (orient X ![a,b,c,e]) = SignType.sign (orient X ![a,b,c,d]) := by
  have hp := congrArg (fun f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ => f (X e))
    (coexist_face_proportional X hgp a b c d hc g hg (ne_of_gt hd))
  simp only [coexistFaceForm_apply, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hp
  rw [hp, div_mul_eq_mul_div, mul_div_assoc]
  exact coexist_sign_mul_pos (div_pos he hd)

end Laminar
