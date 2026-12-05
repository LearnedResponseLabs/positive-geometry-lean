-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace LuceCycles.TwoPaths.InitialLaw

/-- The width diverges and the board size is at most a fixed multiple of its square. -/
theorem critical_width_and_size {d : ℕ → ℝ} {c : ℝ} (h : InCriticalWindow d c) :
    Tendsto (fun k => width (d (k + 1))) atTop atTop ∧
      ∃ B > (0 : ℝ), ∀ᶠ k in atTop, ((k + 1 : ℕ) : ℝ) ≤ B * width (d (k + 1)) ^ 2 := by
  let B := c ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hs : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) ≤ B * width (d (k + 1)) ^ 2 := by
    filter_upwards [h.2.2.eventually_lt_const (show c ^ 2 < B by dsimp [B]; linarith)] with k hk
    have hd := (h.2.1 _ (Nat.succ_pos k)).1
    rw [width, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hd)]
    exact hk.le
  refine ⟨tendsto_atTop.2 ?_, B, hB, hs⟩
  intro x
  have hn : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hs, hn.eventually_ge_atTop (B * x ^ 2)] with k hk hlarge
  have hw : 0 < width (d (k + 1)) := inv_pos.mpr (h.2.1 _ (Nat.succ_pos k)).1
  have hsq : x ^ 2 ≤ width (d (k + 1)) ^ 2 :=
    le_of_mul_le_mul_left (hlarge.trans hk) hB
  exact le_of_sq_le_sq hsq hw.le

/-- The floor in the window length preserves the vanishing ratio of length to width squared. -/
theorem window_length_ratio :
    Tendsto (fun w : ℝ => (windowLength w : ℝ) / w ^ 2) atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 10 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun w => div_nonneg (Nat.cast_nonneg _) (sq_nonneg w)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  calc
    (windowLength w : ℝ) / w ^ 2 ≤ w ^ (19 / 10 : ℝ) / w ^ 2 :=
      div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hw.le _)) (sq_nonneg _)
    _ = w ^ (-(1 / 10) : ℝ) := by
      rw [← Real.rpow_natCast w 2, ← Real.rpow_sub hw]
      norm_num

private theorem inv_width_sq :
    Tendsto (fun w : ℝ => (w ^ 2)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).inv_tendsto_atTop

private theorem ceil_ratio {f : ℝ → ℝ} (hf : ∀ᶠ w in atTop, 0 ≤ f w)
    (h : Tendsto (fun w => f w / w ^ 2) atTop (𝓝 0)) :
    Tendsto (fun w => (⌈f w⌉₊ : ℝ) / w ^ 2) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun w => f w / w ^ 2 + (w ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using h.add inv_width_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun w => div_nonneg (Nat.cast_nonneg _) (sq_nonneg w)) ?_
  filter_upwards [hf] with w hw
  rw [← one_div, ← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hw).le (sq_nonneg _)

theorem separation_ratio {K : ℝ} (hK : 0 < K) :
    Tendsto (fun w : ℝ => (⌈K * w * Real.log w⌉₊ : ℝ) / w ^ 2) atTop (𝓝 0) := by
  apply ceil_ratio
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    exact mul_nonneg (mul_nonneg hK.le (zero_le_one.trans hw)) (Real.log_nonneg hw)
  · have hlog : Tendsto (fun w : ℝ => Real.log w / w) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine (show Tendsto (fun w => K * (Real.log w / w)) atTop (𝓝 0) by
      simpa only [mul_zero] using hlog.const_mul K).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with w hw
    field_simp

private theorem double_width_ceil_ratio :
    Tendsto (fun w : ℝ => (⌈2 * w⌉₊ : ℝ) / w ^ 2) atTop (𝓝 0) := by
  apply ceil_ratio
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
    positivity
  · refine (show Tendsto (fun w : ℝ => 2 * w⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with w hw
    field_simp

/-- The explicit bounds of Steps 3 and 4 vanish, including the schedule ceiling. -/
theorem merger_error_limit (arr : Arrangement) {p₀ : ℝ} (hp₀ : 0 < p₀) {N R : ℝ → ℕ}
    (hN : Tendsto (fun w => (N w : ℝ) / w ^ 2) atTop (𝓝 0))
    (hR : Tendsto (fun w => (R w : ℝ) / w ^ 2) atTop (𝓝 0)) :
    Tendsto (fun w => mergerBound arr p₀ w (N w) (R w)) atTop (𝓝 0) := by
  let H (w : ℝ) := (N w : ℝ) / w ^ 2 + 2 * ((R w : ℝ) / w ^ 2)
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hN.add (hR.const_mul 2)
  have hi : Tendsto (fun w : ℝ => 2 * w⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
  cases arr
  · refine (show Tendsto (fun w => (8 / p₀) * (H w + 2 * w⁻¹)) atTop (𝓝 0) by
      simpa only [add_zero, mul_zero] using (hH.add hi).const_mul (8 / p₀)).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with w hw
    simp only [mergerBound, if_true, H, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hp₀.ne']
  · have hSum : Tendsto (fun w => 2 * H w + (⌈2 * w⌉₊ : ℝ) / w ^ 2 + (w ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (((hH.const_mul 2).add double_width_ceil_ratio).add inv_width_sq)
    refine (show Tendsto (fun w =>
      (8 / p₀) * (2 * w⁻¹ + 2 * (2 * H w + (⌈2 * w⌉₊ : ℝ) / w ^ 2 + (w ^ 2)⁻¹)))
      atTop (𝓝 0) by
        simpa only [mul_zero, add_zero] using (hi.add (hSum.const_mul 2)).const_mul (8 / p₀)).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with w hw
    simp only [mergerBound, reduceCtorEq, if_false, H, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hp₀.ne']

end LuceCycles.TwoPaths.InitialLaw
