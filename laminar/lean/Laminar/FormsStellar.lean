/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsInterpolation
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_signed_stellar_nondegenerate (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ)
    (hd : (homog y).det ≠ 0)
    (hx : ∀ i, (homog (Function.update y i x)).det ≠ 0)
    (hwx : ∀ i l, l ≠ i → (homog (Function.update (Function.update y i w) l x)).det ≠ 0) :
    signedForm y x = ∑ i, signedForm (Function.update y i w) x := by
  let D := (homog y).det
  let u := fun i => (homog (Function.update y i w)).det / D
  let v := fun i => (homog (Function.update y i x)).det / D
  have hD : D ≠ 0 := hd
  have hv : ∀ i, v i ≠ 0 := fun i => div_ne_zero (hx i) hD
  have hwi (i) : (homog (Function.update y i w)).det = D * u i := by
    dsimp [u]; field_simp
  have hxi (i) : (homog (Function.update y i x)).det = D * v i := by
    dsimp [v]; field_simp
  have hdbl (i l) (h : l ≠ i) :
      (homog (Function.update (Function.update y i w) l x)).det = D * (u i * v l - u l * v i) :=
    forms_det_double y w x hd i l h.symm
  have huv : ∀ i l, i ≠ l → u i * v l - u l * v i ≠ 0 := by
    intro i l h hz
    have := hwx i l h.symm
    rw [hdbl i l h.symm, hz, mul_zero] at this
    exact this rfl
  have hbase : signedForm y x = (1 / D) * (1 / ∏ i, v i) := by
    unfold signedForm
    simp_rw [hxi]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change D ^ k / (D ^ (k + 1) * ∏ i, v i) = _
    rw [pow_succ, mul_assoc, ← div_div, div_self (pow_ne_zero k hD)]
    simp [div_eq_mul_inv, mul_comm]
  have hterm (i) : signedForm (Function.update y i w) x =
      (1 / D) * (u i ^ k / (v i * ∏ l ∈ Finset.univ.erase i, (u i * v l - u l * v i))) := by
    unfold signedForm
    rw [hwi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_idem, hxi]
    have hp : (∏ l ∈ Finset.univ.erase i, (homog (Function.update (Function.update y i w) l x)).det) =
        D ^ k * ∏ l ∈ Finset.univ.erase i, (u i * v l - u l * v i) := by
      calc
        _ = ∏ l ∈ Finset.univ.erase i, D * (u i * v l - u l * v i) := by
          exact Finset.prod_congr rfl (fun l hl => hdbl i l (Finset.mem_erase.mp hl).1)
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [hp, mul_pow]
    calc
      _ = (D ^ k * u i ^ k) / (D ^ k * (D * (v i * ∏ l ∈ Finset.univ.erase i, (u i * v l - u l * v i)))) := by
        congr 1; ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero k hD)]; simp [div_eq_mul_inv]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← forms_stellar_scalar u v hv huv, hbase]

lemma forms_update_rebase (y : Fin (k + 1) → Fin k → ℝ) (w : Fin k → ℝ)
    (i l : Fin (k + 1)) (h : i ≠ l) :
    Function.update (Function.update y i w) l (y i) =
      Function.update y l w ∘ Equiv.swap i l := by
  funext j
  by_cases hi : j = i
  · subst j; simp [h]
  by_cases hl : j = l
  · subst j; simp [h]
  · simp [Function.comp_def, hi, hl, Equiv.swap_apply_of_ne_of_ne hi hl]

theorem signedForm_stellar (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ)
    (hx : ∀ i, (homog (Function.update y i x)).det ≠ 0)
    (hwx : ∀ i l, l ≠ i → (homog (Function.update (Function.update y i w) l x)).det ≠ 0) :
    signedForm y x = ∑ i, signedForm (Function.update y i w) x := by
  by_cases hd : (homog y).det ≠ 0
  · exact forms_signed_stellar_nondegenerate y w x hd hx hwx
  have hd0 : (homog y).det = 0 := not_ne_iff.mp hd
  by_cases ha : ∀ i, (homog (Function.update y i w)).det = 0
  · have hk : k ≠ 0 := by
      intro hk; subst k
      simpa [homog, Matrix.det_unique] using hd0
    simp only [signedForm, hd0, ha, zero_pow hk, zero_div, Finset.sum_const_zero]
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have hzx : ∀ l, (homog (Function.update (Function.update y i w) l x)).det ≠ 0 := by
    intro l
    by_cases hl : l = i
    · subst l; simpa only [Function.update_idem] using hx i
    · exact hwx i l hl
  have hzax : ∀ a l, l ≠ a →
      (homog (Function.update (Function.update (Function.update y i w) a (y i)) l x)).det ≠ 0 := by
    intro a l hla
    by_cases ha : a = i
    · subst a; simpa only [Function.update_idem, Function.update_eq_self] using hx l
    rw [forms_update_rebase y w i a (Ne.symm ha), forms_update_perm, forms_det_perm,
      Equiv.Perm.sign_swap (Ne.symm ha)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_ne_zero]
    by_cases hl : l = i
    · subst l; simpa only [Equiv.swap_apply_left, Function.update_idem] using hx a
    · simpa only [Equiv.swap_apply_of_ne_of_ne hl hla] using hwx a l hla
  have he := forms_signed_stellar_nondegenerate (Function.update y i w) (y i) x hi hzx hzax
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at he
  simp only [Function.update_idem, Function.update_eq_self] at he
  have hs : (∑ a ∈ Finset.univ.erase i, signedForm (Function.update (Function.update y i w) a (y i)) x) =
      -(∑ a ∈ Finset.univ.erase i, signedForm (Function.update y a w) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hai := (Finset.mem_erase.mp ha).1
    rw [forms_update_rebase y w i a hai.symm, signedForm_perm, Equiv.Perm.sign_swap hai.symm]
    simp
  rw [hs] at he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith

theorem simplexForm_stellar_interior (y : Fin (k + 1) → Fin k → ℝ) (w x : Fin k → ℝ) (hD : (homog y).det ≠ 0)
    (hw : ∀ i, 0 < (homog (Function.update y i w)).det / (homog y).det)
    (hx : ∀ i, (homog (Function.update y i x)).det ≠ 0)
    (hwx : ∀ i l, l ≠ i → (homog (Function.update (Function.update y i w) l x)).det ≠ 0) :
    simplexForm y x = ∑ i, simplexForm (Function.update y i w) x := by
  have hs (i) : SignType.sign (homog (Function.update y i w)).det = SignType.sign (homog y).det := by
    rcases (div_pos_iff.mp (hw i)) with h | h
    · rw [sign_pos h.1, sign_pos h.2]
    · rw [sign_neg h.1, sign_neg h.2]
  simp_rw [simplexForm_eq_sign_mul, hs]
  rw [← Finset.mul_sum, signedForm_stellar y w x hx hwx]
end Laminar
