/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Modes
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma projection_ones_fix {n : ℕ} (v : Fin n → ℝ) (hv : ∑ j, v j = 0) :
    (Layer1.projection (ones n)).mulVec v = v := by
  funext i
  change (∑ j, ((if i=j then 1 else 0) - ones n i * ones n j / Layer1.normSq (ones n)) * v j) = v i
  simp only [ones, normSq_ones, one_mul, sub_mul, Finset.sum_sub_distrib]
  simp [← Finset.mul_sum, hv]

lemma compressed_cyclic {n : ℕ} (t : ℝ) (h0 : 0 < t) (hp : t < Real.pi)
    (hn : wave ((n : ℝ)*(2*t)) = 1) :
    let c : Fin n → ℝ := fun j => Real.cos ((j.val : ℝ)*(2*t))
    let s : Fin n → ℝ := fun j => Real.sin ((j.val : ℝ)*(2*t))
    (∑ j, c j = 0) ∧ (∑ j, s j = 0) ∧
    (compressed (ones n)).mulVec c = -Real.cot t • s ∧
    (compressed (ones n)).mulVec s = Real.cot t • c := by
  dsimp only
  let c : Fin n → ℝ := fun j => Real.cos ((j.val : ℝ)*(2*t))
  let s : Fin n → ℝ := fun j => Real.sin ((j.val : ℝ)*(2*t))
  let d : ℂ := 2/(1-wave (2*t))
  have hw := wave_sum_zero hn (wave_ne_one (t:=2*t) (by linarith) (by linarith))
  have hc : ∑ j, c j = 0 := by
    have he := congrArg Complex.re hw
    simpa only [Complex.re_sum, wave_re, Complex.zero_re] using he
  have hs : ∑ j, s j = 0 := by
    have he := congrArg Complex.im hw
    simpa only [Complex.im_sum, wave_im, Complex.zero_im] using he
  have hsc : (signMatrix n).mulVec c = -Real.cot t • s - d.re • ones n := by
    funext i
    have he := congrArg Complex.re (sign_wave i t h0 hp)
    simpa only [hn, one_add_one_eq_two, Complex.sub_re, Complex.re_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, zero_sub, neg_mul, wave_re, wave_im, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, c, s, d] using he
  have hss : (signMatrix n).mulVec s = Real.cot t • c - d.im • ones n := by
    funext i
    have he := congrArg Complex.im (sign_wave i t h0 hp)
    simpa only [hn, one_add_one_eq_two, Complex.sub_im, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, zero_sub, neg_mul, wave_re, wave_im, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, c, s, d] using he
  refine ⟨hc,hs,?_,?_⟩
  · change (compressed (ones n)).mulVec c = _
    rw [compressed, weightedSign_ones, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      projection_ones_fix c hc, hsc, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, projection_ones_fix s hs, projection_kills, smul_zero, sub_zero]
  · change (compressed (ones n)).mulVec s = _
    rw [compressed, weightedSign_ones, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      projection_ones_fix s hs, hss, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, projection_ones_fix c hc, projection_kills, smul_zero, sub_zero]

def oddCos (n a : ℕ) : Fin n → ℝ := fun j =>
  Real.cos ((j.val : ℝ)*(2*(((a : ℝ)+1)*Real.pi/n)))
def oddSin (n a : ℕ) : Fin n → ℝ := fun j =>
  Real.sin ((j.val : ℝ)*(2*(((a : ℝ)+1)*Real.pi/n)))

lemma odd_modes {n a : ℕ} (ha : 2*(a+1) ≤ n) :
    (∑ j, oddCos n a j = 0) ∧ (∑ j, oddSin n a j = 0) ∧
    (compressed (ones n)).mulVec (oddCos n a) = -oddPairs n a • oddSin n a ∧
    (compressed (ones n)).mulVec (oddSin n a) = oddPairs n a • oddCos n a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have har : 2*((a : ℝ)+1) ≤ n := by exact_mod_cast ha
  have h0 : 0 < ((a : ℝ)+1)*Real.pi/n := by positivity
  have hp : ((a : ℝ)+1)*Real.pi/n < Real.pi := by
    apply (div_lt_iff₀ hn).mpr
    nlinarith [mul_le_mul_of_nonneg_right har Real.pi_pos.le, mul_pos hn Real.pi_pos]
  apply compressed_cyclic _ h0 hp
  have he : (n : ℝ)*(2*(((a : ℝ)+1)*Real.pi/n)) = ((2*(a+1) : ℕ) : ℝ)*Real.pi := by
    push_cast
    field_simp
    <;> ring
  rw [he, wave_pi]
  simp [pow_mul]

lemma oddCos_phase (n a : ℕ) (j : Fin n) :
    oddCos n a j = Real.cos (((a : ℝ)+1)*(2*Real.pi*j.val/n)) := by
  unfold oddCos
  congr 1
  ring
lemma oddSin_phase (n a : ℕ) (j : Fin n) :
    oddSin n a j = Real.sin (((a : ℝ)+1)*(2*Real.pi*j.val/n)) := by
  unfold oddSin
  congr 1
  ring
lemma odd_zero_cos {n a : ℕ} (ha : 2*(a+1)=n) (j : Fin n) :
    oddCos n a j = (-1 : ℝ)^j.val := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*((a : ℝ)+1)=n := by exact_mod_cast ha
  unfold oddCos
  have he : (j.val : ℝ)*(2*(((a : ℝ)+1)*Real.pi/n)) = (j.val : ℝ)*Real.pi := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => (j.val : ℝ)*Real.pi*x) hr]
  rw [he, Real.cos_nat_mul_pi]
lemma odd_zero_sin {n a : ℕ} (ha : 2*(a+1)=n) (j : Fin n) :
    oddSin n a j = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*((a : ℝ)+1)=n := by exact_mod_cast ha
  unfold oddSin
  have he : (j.val : ℝ)*(2*(((a : ℝ)+1)*Real.pi/n)) = (j.val : ℝ)*Real.pi := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => (j.val : ℝ)*Real.pi*x) hr]
  rw [he, Real.sin_nat_mul_pi]
end CyclicPoint.Layer6
