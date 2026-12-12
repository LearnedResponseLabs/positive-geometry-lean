/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.ExtensionsUniversalPair

noncomputable section
namespace Conj43

lemma universal_triangle_ray_grad (t : ℝ) (ht : 0 < t) (ht₂ : t < Real.pi / 2) :
    necklaceGradient triangleBAP ![0, t, 2 * t] =
      ![Real.log (2 * Real.cos t), 0, -Real.log (2 * Real.cos t)] := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])).ne'
  have hc := (Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], ht₂⟩)).ne'
  have hf : Real.log (Real.sin (2 * t)) = Real.log (2 * Real.cos t) + Real.log (Real.sin t) := by
    rw [Real.sin_two_mul, show 2 * Real.sin t * Real.cos t = 2 * Real.cos t * Real.sin t by ring,
      Real.log_mul (by positivity) hs]
  rw [universal_triangle_grad, show 2 * t - t = t by ring, Real.sin_pi_sub, hf]
  ext i
  fin_cases i <;> simp

lemma universal_triangle_ray_quot (s t : ℝ) :
    quotNorm triangleBAP (![0, s, 2 * s] - ![0, t, 2 * t]) = Real.sqrt 2 * |s - t| := by
  rw [universal_triangle_quot, ← abs_neg (s - t), ← universal_norm_opposite]
  congr 1
  ext i
  fin_cases i <;> simp [Pi.sub_apply] <;> ring

lemma universal_hasDerivAt_log_cos {t : ℝ} (ht : Real.cos t ≠ 0) :
    HasDerivAt (fun u => Real.log (2 * Real.cos u)) (-Real.tan t) t := by
  convert ((Real.hasDerivAt_cos t).const_mul 2).log (mul_ne_zero two_ne_zero ht) using 1
  rw [Real.tan_eq_sin_div_cos]
  ring

theorem triangle_inverse_lipschitz_exact (η : ℝ) (hη : 0 < η) (hη3 : η < Real.pi / 3)
    (c : ℝ) (hc : c < Real.cot η) :
    ∃ θ ∈ marginSet triangleBAP η, ∃ θ' ∈ marginSet triangleBAP η,
      c * euclidNorm (necklaceGradient triangleBAP θ - necklaceGradient triangleBAP θ') <
        quotNorm triangleBAP (θ - θ') := by
  let f : ℝ → ℝ := fun t => Real.log (2 * Real.cos t)
  have hcos {t : ℝ} (ht : 0 < t) (ht₂ : t < Real.pi / 2) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht₂⟩
  have hη₂ : η < Real.pi / 2 := by linarith [Real.pi_pos]
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hη hη₂
  have hinv : Real.cot η * Real.tan η = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    have hs := (Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])).ne'
    field_simp [(hcos hη hη₂).ne', hs]
  have hct := mul_lt_mul_of_pos_right hc htan
  rw [hinv] at hct
  have hct_cont : ContinuousAt (fun t => c * Real.tan t) η :=
    (Real.continuousAt_tan.mpr (hcos hη hη₂).ne').const_mul c
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hct_cont (1 - c * Real.tan η) (by linarith)
  let t := η + min (r / 2) ((Real.pi - 3 * η) / 2)
  have hηt : η < t := by
    have hh : 0 < min (r / 2) ((Real.pi - 3 * η) / 2) := lt_min (by positivity) (by linarith)
    dsimp [t]
    linarith
  have htcap : t ≤ (Real.pi - η) / 2 := by
    dsimp [t]
    linarith [min_le_right (r / 2) ((Real.pi - 3 * η) / 2)]
  have ht₂ : t < Real.pi / 2 := by linarith
  have htr : t - η < r := by
    dsimp [t]
    linarith [min_le_left (r / 2) ((Real.pi - 3 * η) / 2)]
  have hf (u : ℝ) (hu : u ∈ Set.Icc η t) : HasDerivAt f (-Real.tan u) u :=
    universal_hasDerivAt_log_cos (hcos (hη.trans_le hu.1) (hu.2.trans_lt ht₂)).ne'
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => -Real.tan u) hηt
    (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
    (fun v hv => hf v (Set.Ioo_subset_Icc_self hv))
  have huη := hu.1
  have hut := hu.2
  have hnear_u := hnear (show dist u η < r by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr huη)]
    linarith)
  rw [Real.dist_eq] at hnear_u
  have hc_u : c * Real.tan u < 1 := by linarith [(abs_lt.mp hnear_u).2]
  have hfd : f η - f t = Real.tan u * (t - η) := by
    have := (eq_div_iff (sub_ne_zero.mpr hηt.ne')).mp hslope
    linarith
  have hfd₀ : 0 ≤ f η - f t := by
    rw [hfd]
    exact mul_nonneg (Real.tan_pos_of_pos_of_lt_pi_div_two (hη.trans huη) (hut.trans ht₂)).le
      (sub_nonneg.mpr hηt.le)
  refine ⟨![0, η, 2 * η], (universal_triangle_margin _ _ _).mpr ⟨le_rfl, by linarith, by linarith⟩,
    ![0, t, 2 * t], (universal_triangle_margin _ _ _).mpr ⟨hηt.le, by linarith, by linarith⟩, ?_⟩
  rw [universal_triangle_ray_quot, abs_of_neg (sub_neg.mpr hηt),
    universal_triangle_ray_grad η hη hη₂, universal_triangle_ray_grad t (hη.trans hηt) ht₂]
  change c * euclidNorm (![f η, 0, -f η] - ![f t, 0, -f t]) < _
  have hg : (![f η, 0, -f η] - ![f t, 0, -f t] : Fin 3 → ℝ) = ![f η - f t, 0, -(f η - f t)] := by
    ext i
    fin_cases i <;> simp [Pi.sub_apply] ; ring
  rw [hg, universal_norm_opposite, abs_of_nonneg hfd₀, hfd]
  have h := mul_lt_mul_of_pos_right hc_u (sub_pos.mpr hηt)
  have hs := mul_lt_mul_of_pos_left h (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  linarith

end Conj43
