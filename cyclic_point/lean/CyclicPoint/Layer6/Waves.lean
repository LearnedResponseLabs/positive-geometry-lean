/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Complex.BigOperators
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer6

def wave (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩
@[simp] lemma wave_re (t : ℝ) : (wave t).re = Real.cos t := rfl
@[simp] lemma wave_im (t : ℝ) : (wave t).im = Real.sin t := rfl
@[simp] lemma wave_zero : wave 0 = 1 := by apply Complex.ext <;> simp [wave]
lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  apply Complex.ext <;> simp [wave, Real.cos_add, Real.sin_add] <;> ring
lemma wave_nat (t : ℝ) (n : ℕ) : wave ((n : ℝ)*t) = wave t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add_one, add_mul, one_mul, wave_add, ih, pow_succ]
lemma wave_pi (a : ℕ) : wave ((a : ℝ)*Real.pi) = (-1 : ℂ)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_add_one, add_mul, one_mul, wave_add, ih, pow_succ]
    congr 1
    apply Complex.ext <;> simp [wave]


lemma sign_geometric (n i : ℕ) (hi : i < n) (z : ℂ) :
    (∑ j ∈ Finset.range n, if i < j then z^j else if j < i then -z^j else 0) * (1-z) =
      (1+z)*z^i - (1+z^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : i < n
    · rw [if_pos h, add_mul, ih h, pow_succ]
      ring
    · have he : i = n := by omega
      subst i
      simp only [lt_self_iff_false, ite_false, add_zero]
      have hs : (∑ j ∈ Finset.range n, if n < j then z^j else if j < n then -z^j else 0) =
          -(∑ j ∈ Finset.range n, z^j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.mem_range.mp hj, show ¬ n < j by have := Finset.mem_range.mp hj; omega]
      rw [hs, neg_mul, geom_sum_mul_neg, pow_succ]
      ring

lemma sign_wave_scaled {n : ℕ} (i : Fin n) (t : ℝ) :
    (∑ j : Fin n, (signMatrix n i j : ℂ) * wave ((j.val : ℝ)*t)) * (1-wave t) =
      (1+wave t)*wave ((i.val : ℝ)*t) - (1+wave ((n : ℝ)*t)) := by
  simp only [wave_nat]
  have he : (∑ j : Fin n, (signMatrix n i j : ℂ) * wave t ^ j.val) =
      ∑ j ∈ Finset.range n, if i.val < j then wave t ^ j else if j < i.val then -(wave t ^ j) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [signMatrix, hij, show i.val < j.val from hij]
    · by_cases hji : j < i
      · simp [signMatrix, hij, hji, show ¬ i.val < j.val from hij, show j.val < i.val from hji]
      · simp [signMatrix, hij, hji, show ¬ i.val < j.val from hij, show ¬ j.val < i.val from hji]
  rw [he]
  exact sign_geometric n i.val i.isLt (wave t)

lemma wave_ne_one {t : ℝ} (h0 : 0 < t) (h2 : t < 2*Real.pi) : wave t ≠ 1 := by
  intro h
  have hc : Real.cos t = 1 := congrArg Complex.re h
  have ht := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp hc
  linarith

lemma wave_sum_zero {n : ℕ} {t : ℝ} (hn : wave ((n : ℝ)*t) = 1)
    (ht : wave t ≠ 1) : ∑ j : Fin n, wave ((j.val : ℝ)*t) = 0 := by
  simp only [wave_nat] at hn ⊢
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (Ne.symm ht))
  rw [geom_sum_mul_neg, hn, sub_self]

lemma wave_cot (t : ℝ) (hs : Real.sin t ≠ 0) :
    (1-wave (2*t)) * ((Real.cot t : ℂ)*Complex.I) = 1+wave (2*t) := by
  have hp := congrArg (fun x : ℝ => Real.cos t * x) (Real.sin_sq_add_cos_sq t)
  apply Complex.ext <;> simp only [wave, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one,
    Real.cos_two_mul, Real.sin_two_mul, Real.cot_eq_cos_div_sin] <;> field_simp <;>
    nlinarith [Real.sin_sq_add_cos_sq t, hp]
lemma sign_wave {n : ℕ} (i : Fin n) (t : ℝ) (h0 : 0 < t) (hp : t < Real.pi) :
    (∑ j : Fin n, (signMatrix n i j : ℂ) * wave ((j.val : ℝ)*(2*t))) =
      ((Real.cot t : ℂ)*Complex.I) * wave ((i.val : ℝ)*(2*t)) -
        (1+wave ((n : ℝ)*(2*t))) / (1-wave (2*t)) := by
  have hz := sub_ne_zero.mpr (Ne.symm (wave_ne_one (t:=2*t) (by linarith) (by linarith)))
  apply (mul_right_cancel₀ hz)
  rw [sign_wave_scaled, sub_mul, div_mul_cancel₀ _ hz]
  rw [show (((Real.cot t : ℂ)*Complex.I) * wave ((i.val : ℝ)*(2*t))) *
      (1-wave (2*t)) = ((1-wave (2*t))*((Real.cot t : ℂ)*Complex.I)) *
      wave ((i.val : ℝ)*(2*t)) by ring,
    wave_cot t (Real.sin_pos_of_pos_of_lt_pi h0 hp).ne']

lemma sign_negacyclic {n : ℕ} (t : ℝ) (h0 : 0 < t) (hp : t < Real.pi)
    (hn : wave ((n : ℝ)*(2*t)) = -1) :
    (signMatrix n).mulVec (fun j => Real.cos ((j.val : ℝ)*(2*t))) =
      (fun j => -Real.cot t * Real.sin ((j.val : ℝ)*(2*t))) ∧
    (signMatrix n).mulVec (fun j => Real.sin ((j.val : ℝ)*(2*t))) =
      fun j => Real.cot t * Real.cos ((j.val : ℝ)*(2*t)) := by
  constructor
  · funext i
    have he := congrArg Complex.re (sign_wave i t h0 hp)
    simpa only [hn, add_neg_cancel, zero_div, sub_zero, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, zero_sub, neg_mul, wave_re, wave_im, Matrix.mulVec, dotProduct] using he
  · funext i
    have he := congrArg Complex.im (sign_wave i t h0 hp)
    simpa only [hn, add_neg_cancel, zero_div, sub_zero, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, zero_sub, neg_mul, wave_re, wave_im, Matrix.mulVec, dotProduct] using he
end CyclicPoint.Layer6
