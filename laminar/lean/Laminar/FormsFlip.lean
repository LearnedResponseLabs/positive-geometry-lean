/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsGeneric
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_alternating_sum (X : Config (k + 2) k) (x : Fin k → ℝ) (hx : Generic X x) :
    ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * signedForm (X ∘ j.succAbove) x = 0 := by
  have hbase : ∀ i, (homog (Function.update (X ∘ Fin.succ) i x)).det ≠ 0 :=
    forms_generic_update X x hx Fin.succ (Fin.succ_injective _)
  have hrep : ∀ i l, l ≠ i →
      (homog (Function.update (Function.update (X ∘ Fin.succ) i (X 0)) l x)).det ≠ 0 := by
    intro i l _
    rw [forms_update_comp]
    exact forms_generic_update X x hx _
      (forms_update_label_injective Fin.succ (Fin.succ_injective _) 0 (fun j => Fin.succ_ne_zero j) i) l
  have he := signedForm_stellar (X ∘ Fin.succ) (X 0) x hbase hrep
  simp_rw [forms_update_succ_cycle, signedForm_perm, Fin.sign_cycleRange] at he
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  linarith

lemma forms_sign_square (d : ℝ) (hd : d ≠ 0) : (SignType.sign d : ℝ) * (SignType.sign d : ℝ) = 1 := by
  rcases lt_or_gt_of_ne hd with h | h <;> simp [sign_neg, sign_pos, h]

lemma forms_signed_circuit_term (X : Config (k + 2) k) (hgp : GeneralPosition X) (x : Fin k → ℝ)
    (j : Fin (k + 2)) :
    (SignType.sign (cellCircuit X j) : ℝ) * simplexForm (X ∘ j.succAbove) x =
      (-1 : ℝ) ^ (j : ℕ) * signedForm (X ∘ j.succAbove) x := by
  have hd : (homog (X ∘ j.succAbove)).det ≠ 0 :=
    (generalPosition_iff_orient_ne_zero (by omega) X).mp hgp _ Fin.succAbove_right_injective
  rw [simplexForm_eq_sign_mul]
  have hc : cellCircuit X j = (-1 : ℝ) ^ (j : ℕ) * (homog (X ∘ j.succAbove)).det := rfl
  rw [hc, sign_mul, sign_pow]
  norm_num only [sign_neg (show (-1 : ℝ) < 0 by norm_num), SignType.coe_mul,
    SignType.coe_pow, SignType.coe_neg, SignType.coe_one]
  rw [mul_assoc, ← mul_assoc (SignType.sign (homog (X ∘ j.succAbove)).det : ℝ),
    forms_sign_square _ hd, one_mul]

theorem circuit_flip (X : Config (k + 2) k) (hgp : GeneralPosition X) (x : Fin k → ℝ) (hx : Generic X x) :
    ∑ j ∈ posSide X, simplexForm (X ∘ j.succAbove) x = ∑ j ∈ negSide X, simplexForm (X ∘ j.succAbove) x := by
  have hz : ∑ j, (SignType.sign (cellCircuit X j) : ℝ) * simplexForm (X ∘ j.succAbove) x = 0 := by
    simp_rw [forms_signed_circuit_term X hgp x]
    exact forms_alternating_sum X x hx
  have ht (j) : (SignType.sign (cellCircuit X j) : ℝ) * simplexForm (X ∘ j.succAbove) x =
      (if 0 < cellCircuit X j then simplexForm (X ∘ j.succAbove) x else 0) -
        (if cellCircuit X j < 0 then simplexForm (X ∘ j.succAbove) x else 0) := by
    rcases lt_trichotomy (cellCircuit X j) 0 with h | h | h
    · simp [sign_neg h, h, not_lt.mpr h.le]
    · simp [h]
    · simp [sign_pos h, h, not_lt.mpr h.le]
  simp_rw [ht, Finset.sum_sub_distrib] at hz
  simpa only [posSide, negSide, Finset.sum_filter] using sub_eq_zero.mp hz
end Laminar
