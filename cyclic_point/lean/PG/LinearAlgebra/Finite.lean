/- SPDX-License-Identifier: Apache-2.0 -/
module
public import PG.LinearAlgebra.FiniteDefs
import all PG.LinearAlgebra.FiniteDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
noncomputable section
open scoped BigOperators
namespace PG
variable {ι : Type*} (F : Finset ι) (p : ι → ℝ)

theorem variance_expansion (c : ℝ) :
    (∑ i ∈ F, (p i - c)^2) = squares F p - 2*c*total F p + F.card*c^2 := by
  calc
    _ = ∑ i ∈ F, (p i ^ 2 - 2*c*p i + c^2) := by
      apply Finset.sum_congr rfl; intro i hi; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, squares, total]

theorem mean_of_constant (hF : F.Nonempty) {c : ℝ} (hp : ∀ i ∈ F, p i = c) :
    mean F p = c := by
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  have hs : total F p = F.card*c := by
    unfold total
    calc
      _ = ∑ _i ∈ F, c := Finset.sum_congr rfl hp
      _ = _ := by simp
  rw [mean, hs]; exact mul_div_cancel_left₀ c hcard

theorem varianceIdentity (hF : F.Nonempty) :
    (∑ i ∈ F, (p i - mean F p)^2) = squares F p - (total F p)^2 / F.card ∧
    ((∑ i ∈ F, (p i - mean F p)^2) = 0 ↔ ConstantOn F p) := by
  have hn : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  constructor
  · rw [variance_expansion, mean]
    field_simp <;> ring
  · constructor
    · intro hz
      refine ⟨mean F p, ?_⟩
      intro i hi
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ F) => sq_nonneg (p j - mean F p))).mp hz i hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz')
    · rintro ⟨c, hc⟩
      rw [mean_of_constant F p hF hc]
      apply Finset.sum_eq_zero
      intro i hi; rw [hc i hi]; simp

theorem cleanBound (hF : F.Nonempty) (hp : ∀ i ∈ F, 0 < p i) :
    0 < squares F p ∧ (total F p)^2 ≤ (F.card : ℝ) * squares F p ∧
    ((total F p)^2 = (F.card : ℝ) * squares F p ↔ ConstantOn F p) := by
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hvar := varianceIdentity F p hF
  have hnn : 0 ≤ ∑ i ∈ F, (p i - mean F p)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hle : (total F p)^2 / F.card ≤ squares F p := by rw [hvar.1] at hnn; linarith
  refine ⟨Finset.sum_pos (fun i hi => sq_pos_of_pos (hp i hi)) hF, ?_, ?_⟩
  · nlinarith [(div_le_iff₀ hn).mp hle]
  · rw [← hvar.2, hvar.1]
    constructor
    · intro he; apply sub_eq_zero.mpr
      apply (eq_div_iff hn.ne').mpr
      nlinarith
    · intro he
      have := (eq_div_iff hn.ne').mp (sub_eq_zero.mp he)
      nlinarith

theorem uniformPart (hF : F.Nonempty) (c : ℝ) (hc : c ≠ 0)
    (hp : ∀ i ∈ F, p i = c) : participation F p = F.card := by
  have hn : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  have hs : total F p = F.card*c := by
    unfold total; calc
      _ = ∑ _i ∈ F, c := Finset.sum_congr rfl hp
      _ = _ := by simp
  have hss : squares F p = F.card*c^2 := by
    unfold squares; calc
      _ = ∑ _i ∈ F, c^2 := Finset.sum_congr rfl (fun i hi => by rw [hp i hi])
      _ = _ := by simp
  rw [participation,hs,hss]
  field_simp <;> ring

theorem scalePart (c : ℝ) (hc : c ≠ 0) :
    participation F (fun i => c * p i) = participation F p := by
  have hs : total F (fun i => c * p i) = c * total F p := by simp [total, Finset.mul_sum]
  have hss : squares F (fun i => c * p i) = c^2 * squares F p := by
    simp [squares, mul_pow, Finset.mul_sum]
  rw [participation,hs,hss,mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  rfl

theorem averaging (hF : F.Nonempty) (hp : ∀ i ∈ F, 0 < p i)
    (A A2 B B2 : ℝ) (hA : 0 < A) (hA2 : 0 < A2) (hB : 0 ≤ B) (hB2 : 0 ≤ B2) :
    let m := mean F p
    let N := (total F p * A + B)^2
    let D := squares F p * A2 + B2
    let Dm := squares F (fun _ => m) * A2 + B2
    0 < m ∧ total F (fun _ => m) = total F p ∧
    (total F (fun _ => m) * A + B)^2 = N ∧
    0 < D ∧ 0 < Dm ∧ Dm ≤ D ∧
    (Dm = D ↔ ConstantOn F p) ∧
    N / D ≤ N / Dm ∧ (N / D < N / Dm ↔ ¬ ConstantOn F p) := by
  dsimp only
  have hn : 0 < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hs : 0 < total F p := Finset.sum_pos hp hF
  have hm : 0 < mean F p := div_pos hs hn
  have heq : total F (fun _ => mean F p) = total F p := by
    simp only [total, Finset.sum_const, nsmul_eq_mul]
    change (F.card : ℝ) * (total F p / F.card) = total F p
    field_simp
  have hsq : squares F (fun _ => mean F p) = (total F p)^2 / F.card := by
    simp only [squares, Finset.sum_const, nsmul_eq_mul, mean]
    field_simp <;> ring
  have hb := cleanBound F p hF hp
  have hsm := (cleanBound F (fun _ => mean F p) hF (fun _ _ => hm)).1
  have hd : 0 < squares F p * A2 + B2 := add_pos_of_pos_of_nonneg (mul_pos hb.1 hA2) hB2
  have hdm : 0 < squares F (fun _ => mean F p) * A2 + B2 :=
    add_pos_of_pos_of_nonneg (mul_pos hsm hA2) hB2
  have hle : squares F (fun _ => mean F p) ≤ squares F p := by
    rw [hsq, div_le_iff₀ hn]; nlinarith [hb.2.1]
  have hdeq : squares F (fun _ => mean F p) * A2 + B2 = squares F p * A2 + B2 ↔ ConstantOn F p := by
    rw [add_left_inj, mul_left_inj' hA2.ne', hsq, div_eq_iff hn.ne']
    convert hb.2.2 using 1 <;> ring_nf
  have hdle : squares F (fun _ => mean F p) * A2 + B2 ≤ squares F p * A2 + B2 := by nlinarith
  have hN : 0 < (total F p * A + B)^2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg (mul_pos hs hA) hB)
  refine ⟨hm, heq, by rw [heq], hd, hdm, hdle, hdeq, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left hN.le hdm hdle
  · rw [div_lt_div_iff₀ hd hdm, mul_lt_mul_iff_right₀ hN, lt_iff_le_and_ne]
    simp only [hdle, true_and]
    exact not_congr hdeq
end PG
