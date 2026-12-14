/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistOrientation

noncomputable section
open Classical
open scoped Matrix
namespace Laminar
variable {n : ℕ}
set_option maxHeartbeats 1000000

lemma coexist_row_label (X : Config n 3) (q : Fin 4 → Fin n) (j : Fin 4) (r : Fin n) :
    coexistRowForm (X ∘ q) j (X r) = orient X (Function.update q j r) := by
  rw [coexistRowForm_apply]
  congr 2
  funext i
  by_cases hi : i = j <;> simp [Function.comp_def, hi]

lemma coexist_row_self (X : Config n 3) (q : Fin 4 → Fin n) (j : Fin 4) :
    coexistRowForm (X ∘ q) j (X (q j)) = orient X q := by
  rw [coexist_row_label, Function.update_eq_self]

lemma coexist_row_zero (X : Config n 3) (q : Fin 4 → Fin n) (i j : Fin 4) (hi : i ≠ j) :
    coexistRowForm (X ∘ q) j (X (q i)) = 0 := by
  rw [coexist_row_label]
  apply coexist_orient_noninjective
  intro hh
  apply hi
  apply hh
  simp [hi]

lemma coexist_row_proportional (X : Config n 3) (hgp : GeneralPosition X)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ i, i ≠ j → g (X (q i)) = 0)
    (hj : g (X (q j)) ≠ 0) :
    coexistRowForm (X ∘ q) j = (orient X q / g (X (q j))) • g := by
  have hc : (Finset.univ.image q).card = 4 := by
    rw [Finset.card_image_of_injective _ hq]; simp
  apply AffineMap.ext_on (gp_span X hgp (Finset.univ.image q) (by omega))
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  by_cases hi : i = j
  · subst i
    rw [coexist_row_self]
    simp [div_mul_cancel₀ _ hj]
  · rw [coexist_row_zero X q i j hi]
    simp [hg i hi]

lemma coexist_row_sign (X : Config n 3) (hgp : GeneralPosition X)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ i, i ≠ j → g (X (q i)) = 0)
    (hj : g (X (q j)) ≠ 0) (z : Fin 3 → ℝ) :
    coexistRowForm (X ∘ q) j z = orient X q * (g z / g (X (q j))) := by
  rw [coexist_row_proportional X hgp q hq j g hg hj]
  simp only [AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma coexist_orient_perm (X : Config n 3) (q : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    orient X (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * orient X q := by
  change (homog ((X ∘ q) ∘ σ)).det = _
  exact forms_det_perm (k := 3) (X ∘ q) σ

lemma coexist_orient_update_config (X : Config n 3) (q : Fin 4 → Fin n)
    (hq : Function.Injective q) (j : Fin 4) (z : Fin 3 → ℝ) :
    orient (Function.update X (q j) z) q = coexistRowForm (X ∘ q) j z := by
  rw [coexistRowForm_apply]
  have he : (Function.update X (q j) z) ∘ q = Function.update (X ∘ q) j z := by
    funext i
    by_cases hi : i = j
    · subst i; simp [Function.comp_def]
    · have hqi : q i ≠ q j := hq.ne hi
      simp [Function.comp_def, hi, hqi]
  change (homog ((Function.update X (q j) z) ∘ q)).det = _
  rw [he]

lemma coexist_row_combo (X : Config n 3) (q : Fin 4 → Fin n) (j : Fin 4)
    (x y : Fin 3 → ℝ) (a b : ℝ) (hab : a + b = 1) :
    coexistRowForm (X ∘ q) j (a • x + b • y) =
      a * coexistRowForm (X ∘ q) j x + b * coexistRowForm (X ∘ q) j y :=
  affine_combo _ x y a b hab

lemma coexist_row_same_sign (X : Config n 3) (hX : GeneralPosition X)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ i, i ≠ j → g (X (q i)) = 0)
    (hj : 0 < g (X (q j))) (z : Fin 3 → ℝ) (hz : 0 < g z) :
    SignType.sign (coexistRowForm (X ∘ q) j z) = SignType.sign (orient X q) := by
  rw [coexist_row_sign X hX q hq j g hg (ne_of_gt hj) z]
  exact coexist_sign_mul_pos (div_pos hz hj)

lemma coexist_row_opposite_sign (X : Config n 3) (hX : GeneralPosition X)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) (j : Fin 4)
    (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ i, i ≠ j → g (X (q i)) = 0)
    (hj : g (X (q j)) < 0) (z : Fin 3 → ℝ) (hz : 0 < g z) :
    SignType.sign (coexistRowForm (X ∘ q) j z) = -SignType.sign (orient X q) := by
  rw [coexist_row_sign X hX q hq j g hg (ne_of_lt hj) z]
  have hr : 0 < -(g z / g (X (q j))) := neg_pos.mpr (div_neg_of_pos_of_neg hz hj)
  have he : orient X q * (g z / g (X (q j))) =
      -(orient X q * -(g z / g (X (q j)))) := by ring
  rw [he, Left.sign_neg, coexist_sign_mul_pos hr]

lemma coexist_orient_swap (X : Config n 3) (q : Fin 4 → Fin n) (i j : Fin 4) (hij : i ≠ j) :
    orient X (q ∘ Equiv.swap i j) = -orient X q := by
  rw [coexist_orient_perm, Equiv.Perm.sign_swap hij]
  simp

end Laminar
