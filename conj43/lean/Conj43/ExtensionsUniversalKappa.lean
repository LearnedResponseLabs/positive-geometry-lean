/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.UniversalDefs
import Conj43.ExtensionsSharp

noncomputable section
namespace Conj43

lemma universal_cot_double (η : ℝ) (hη : 0 < η) (hη2 : η < Real.pi / 2) :
    Real.cot η - 2 * Real.cot (2 * η) = Real.tan η := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hη (by linarith)).ne'
  have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη2⟩).ne'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
    Real.sin_two_mul, Real.cos_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq η]

theorem kappaStar_three (η : ℝ) (hη : 0 < η) (hη2 : η < Real.pi / 2) :
    kappaStar 3 η = Real.tan η / 3 := by
  norm_num [kappaStar, universal_cot_double η hη hη2]

lemma universal_hasDerivAt_cot {x : ℝ} (hs : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  convert (Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hs using 1
  · funext t
    exact Real.cot_eq_cos_div_sin t
  · congr 1
    nlinarith [Real.sin_sq_add_cos_sq x]

lemma universal_hasDerivAt_mul_cot {x : ℝ} (hs : Real.sin x ≠ 0) :
    HasDerivAt (fun t => t * Real.cot t) (Real.cot x - x / Real.sin x ^ 2) x := by
  convert (hasDerivAt_id x).mul (universal_hasDerivAt_cot hs) using 1
  · rfl
  · change Real.cot x - x / Real.sin x ^ 2 = 1 * Real.cot x + x * (-1 / Real.sin x ^ 2)
    ring

lemma universal_mul_cot_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    x * Real.cot x < 1 := by
  rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc,
    div_lt_one (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  by_cases h : x < Real.pi / 2
  · have hc := Real.cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hx.1, Real.pi_pos], h⟩)
    exact (lt_div_iff₀ hc).mp (by simpa [Real.tan_eq_sin_div_cos] using Real.lt_tan hx.1 h)
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt h)
      (show x ≤ Real.pi + Real.pi / 2 by linarith [hx.2, Real.pi_pos])
    exact (mul_nonpos_of_nonneg_of_nonpos hx.1.le hc).trans_lt
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)

lemma universal_mul_cot_strictConcave :
    StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) (fun t => t * Real.cot t) := by
  have hs (x : ℝ) (hx : x ∈ Set.Ioo 0 Real.pi) : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 Real.pi) (fun x hx =>
    (universal_hasDerivAt_mul_cot (hs x hx)).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx' : x ∈ Set.Ioo 0 Real.pi := interior_subset hx
  have he : deriv (fun t => t * Real.cot t) =ᶠ[nhds x]
      (fun t => Real.cot t - t / Real.sin t ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht
    exact (universal_hasDerivAt_mul_cot (hs t ht)).deriv
  have hd := (universal_hasDerivAt_cot (hs x hx')).sub
    ((hasDerivAt_id x).div ((Real.hasDerivAt_sin x).pow 2) (pow_ne_zero _ (hs x hx')))
  change deriv (deriv (fun t => t * Real.cot t)) x < 0
  rw [he.deriv_eq]
  have hval : -1 / Real.sin x ^ 2 -
      (1 * Real.sin x ^ 2 - x * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) /
        (Real.sin x ^ 2) ^ 2 =
      2 * (x * Real.cot x - 1) / Real.sin x ^ 2 := by
    rw [Real.cot_eq_cos_div_sin]
    norm_num
    field_simp [hs x hx']
    ; ring
  have heq := hd.deriv
  change deriv (fun t => Real.cot t - t / Real.sin t ^ 2) x = _ at heq
  rw [heq]
  change _ - (1 * Real.sin x ^ 2 - x * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) /
    (Real.sin x ^ 2) ^ 2 < 0
  rw [hval]
  exact div_neg_of_neg_of_pos (by linarith [universal_mul_cot_lt_one hx'])
    (sq_pos_of_ne_zero (hs x hx'))

theorem kappaStar_lt_succ (m : ℕ) (hm : 3 ≤ m) (η : ℝ) (hη : 0 < η)
    (hηm : η ≤ Real.pi / ((m : ℝ) + 1)) :
    kappaStar m η < kappaStar (m + 1) η := by
  let h : ℝ → ℝ := fun t => t * Real.cot t
  let x : ℝ := ((m : ℝ) - 1) * η
  let y : ℝ := (m : ℝ) * η
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmul : η * ((m : ℝ) + 1) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp hηm
  have hηx : η < x := by dsimp [x]; nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hmR)]
  have hxy : x < y := by dsimp [x, y]; linarith
  have hyp : y < Real.pi := by dsimp [y]; nlinarith
  have hslope := universal_mul_cot_strictConcave.secant_strict_mono
    (a := η) (x := x) (y := y) ⟨hη, hηx.trans (hxy.trans hyp)⟩
    ⟨hη.trans hηx, hxy.trans hyp⟩ ⟨hη.trans (hηx.trans hxy), hyp⟩
    hηx.ne' (hηx.trans hxy).ne' hxy
  have hk (k : ℕ) (hk : 0 < k) :
      kappaStar k η = (h η - h (((k : ℝ) - 1) * η)) / (((k : ℝ) - 1) * η + η) := by
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    dsimp [kappaStar, h]
    have hden : ((k : ℝ) - 1) * η + η = (k : ℝ) * η := by ring
    rw [hden]
    field_simp
  have hstep : (h η - h x) / (x - η) < (h η - h y) / (y - η) := by
    change (h y - h η) / (y - η) < (h x - h η) / (x - η) at hslope
    simpa only [← neg_div, neg_sub] using neg_lt_neg hslope
  rw [hk m (by omega), hk (m + 1) (by omega)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  change (h η - h x) / (x + η) < (h η - h y) / (y + η)
  have hxden : 0 < x + η := by linarith
  have hyden : 0 < y + η := by linarith
  have hnum : 0 < h η - h x := by
    have hp := kappaStar_pos m hm η hη ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
    rw [hk m (by omega)] at hp
    change 0 < (h η - h x) / (x + η) at hp
    simpa only [zero_mul] using (lt_div_iff₀ hxden).mp hp
  have hratio : (x - η) / (x + η) ≤ (y - η) / (y + η) := by
    apply (div_le_div_iff₀ hxden hyden).mpr
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hxy.le)]
  have hfac (t : ℝ) (ht : η < t) :
      (h η - h t) / (t + η) =
        (h η - h t) / (t - η) * ((t - η) / (t + η)) := by
    field_simp [sub_ne_zero.mpr ht.ne']
  rw [hfac x hηx, hfac y (hηx.trans hxy)]
  exact mul_lt_mul_of_nonneg_of_pos hstep hratio
    (div_nonneg hnum.le (sub_nonneg.mpr hηx.le))
    (div_pos (sub_pos.mpr (hηx.trans hxy)) hyden)

theorem tan_div_three_le_kappaStar (m : ℕ) (hm : 3 ≤ m) (η : ℝ) (hη : 0 < η)
    (hηm : η ≤ Real.pi / m) :
    Real.tan η / 3 ≤ kappaStar m η := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num at hηm
    rw [kappaStar_three η hη (by linarith [Real.pi_pos])]
  | succ m hm ih =>
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hηm' : η ≤ Real.pi / ((m : ℝ) + 1) := by simpa using hηm
    have hηsmall : η ≤ Real.pi / (m : ℝ) := hηm'.trans
      (div_le_div_of_nonneg_left Real.pi_pos.le hmR (by linarith))
    exact (ih hηsmall).trans (kappaStar_lt_succ m hm η hη hηm').le

end Conj43
