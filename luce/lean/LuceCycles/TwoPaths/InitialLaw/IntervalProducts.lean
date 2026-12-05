-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace LuceCycles.TwoPaths.InitialLaw

private theorem avoidance_log {a w : ℝ} (hw : 0 < w) (ha : a < w) :
    -(a / (w - a)) ≤ Real.log (1 - a / w) ∧ Real.log (1 - a / w) ≤ -(a / w) := by
  have hb : 0 < 1 - a / w := sub_pos.mpr ((div_lt_iff₀ hw).2 (by simpa using ha))
  constructor
  · calc
      -(a / (w - a)) = 1 - (1 - a / w)⁻¹ := by
        field_simp [hw.ne', (sub_pos.mpr ha).ne', hb.ne']
        ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hb
  · linarith [Real.log_le_sub_one_of_pos hb]

private theorem avoidance_exp_lower {a w t M A b : ℝ} {m : ℕ}
    (hw : 0 < w) (ha : a < w) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hceil : (m : ℝ) ≤ M * w * t) (hr : a / (w - a) ≤ A / w)
    (hcoef : M * A ≤ b) :
    Real.exp (-(b * t)) ≤ (1 - a / w) ^ m := by
  have hb : 0 < 1 - a / w := sub_pos.mpr ((div_lt_iff₀ hw).2 (by simpa using ha))
  have hloss : (m : ℝ) * (a / (w - a)) ≤ b * t := calc
    _ ≤ (m : ℝ) * (A / w) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ ≤ (M * w * t) * (A / w) := mul_le_mul_of_nonneg_right hceil (div_nonneg hA hw.le)
    _ = M * A * t := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef ht
  rw [← Real.exp_log hb, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hlog := mul_le_mul_of_nonneg_left (avoidance_log hw ha).1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

private theorem primary_product :
    ∀ᶠ w : ℝ in atTop,
      w ^ (-(3 / 4) : ℝ) ≤ (1 - 20 / (19 * w)) ^ primaryLength w ∧
      (1 - 20 / (19 * w)) ^ primaryLength w ≤ w ^ (-(1 / 2) : ℝ) := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with w hw hlog
  have hw₀ : 0 < w := by linarith
  have ha : (20 / 19 : ℝ) < w := by linarith
  have ht : 0 ≤ Real.log w := by linarith
  have hbase : 0 < 1 - (20 / 19 : ℝ) / w :=
    sub_pos.mpr ((div_lt_iff₀ hw₀).2 (by simpa using ha))
  have hcap : (primaryLength w : ℝ) ≤ (17 / 25 : ℝ) * w * Real.log w := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (2 / 3 : ℝ) * w * Real.log w by positivity)
    have hprod : 100 ≤ w * Real.log w := by
      calc
        100 ≤ w := hw
        _ ≤ w * Real.log w := le_mul_of_one_le_right hw₀.le hlog
    unfold primaryLength
    linarith
  have hr : (20 / 19 : ℝ) / (w - 20 / 19) ≤ (11 / 10 : ℝ) / w := by
    rw [div_le_div_iff₀ (sub_pos.mpr ha) hw₀]
    linarith
  rw [show 20 / (19 * w) = (20 / 19 : ℝ) / w by rw [div_div]]
  constructor
  · rw [Real.rpow_def_of_pos hw₀, mul_comm]
    simpa only [neg_mul] using
      (avoidance_exp_lower (b := 3 / 4) hw₀ ha ht (by norm_num) hcap hr (by norm_num))
  · have hcount : (2 / 3 : ℝ) * w * Real.log w ≤ (primaryLength w : ℝ) := Nat.le_ceil _
    have hcost : (1 / 2 : ℝ) * Real.log w ≤
        (primaryLength w : ℝ) * ((20 / 19 : ℝ) / w) := calc
      _ ≤ ((2 / 3 : ℝ) * w * Real.log w) * ((20 / 19 : ℝ) / w) := by
        have hEq : ((2 / 3 : ℝ) * w * Real.log w) * ((20 / 19 : ℝ) / w) =
            (40 / 57 : ℝ) * Real.log w := by
          field_simp
          ring
        rw [hEq]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
    rw [← Real.exp_log hbase, ← Real.exp_nat_mul, Real.rpow_def_of_pos hw₀, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (avoidance_log hw₀ ha).2
      (Nat.cast_nonneg (primaryLength w) : (0 : ℝ) ≤ primaryLength w)
    linarith

private theorem secondary_product :
    ∀ᶠ w : ℝ in atTop,
      (Real.log w) ^ (-(7 : ℝ)) ≤ (1 - 40 / (19 * w)) ^ secondaryLength .fastLast w ∧
      (1 - 40 / (19 * w)) ^ secondaryLength .fastLast w ≤ 1 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with w hw hlog₂ hlog
  have hw₀ : 0 < w := by linarith
  have ha : (40 / 19 : ℝ) < w := by linarith
  have ht : 0 ≤ Real.log (Real.log w) := by exact zero_le_one.trans hlog₂
  have hcap : (secondaryLength .fastLast w : ℝ) ≤ (16 / 5 : ℝ) * w * Real.log (Real.log w) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 3 * w * Real.log (Real.log w) by positivity)
    have hprod : 100 ≤ w * Real.log (Real.log w) := by
      calc
        100 ≤ w := hw
        _ ≤ w * Real.log (Real.log w) := le_mul_of_one_le_right hw₀.le hlog₂
    simp only [secondaryLength, reduceCtorEq, if_false]
    linarith
  have hr : (40 / 19 : ℝ) / (w - 40 / 19) ≤ (13 / 6 : ℝ) / w := by
    rw [div_le_div_iff₀ (sub_pos.mpr ha) hw₀]
    linarith
  rw [show 40 / (19 * w) = (40 / 19 : ℝ) / w by rw [div_div]]
  constructor
  · rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hlog), mul_comm]
    simpa only [neg_mul] using
      (avoidance_exp_lower (b := 7) hw₀ ha ht (by norm_num) hcap hr (by norm_num))
  · have hbase : 0 ≤ 1 - (40 / 19 : ℝ) / w :=
      sub_nonneg.mpr ((div_le_iff₀ hw₀).2 (by simpa using ha.le))
    exact pow_le_one₀ hbase (sub_le_self _ (by positivity))

/-- The exact products of Step 6 are eventually at least the common stop rate and at most one. -/
theorem interval_product_bounds (arr : Arrangement) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∀ᶠ w : ℝ in atTop, w ^ (-(4 / 5) : ℝ) ≤
      intervalBound arr p₀ w (primaryLength w) (secondaryLength arr w) ∧
      intervalBound arr p₀ w (primaryLength w) (secondaryLength arr w) ≤ 1 := by
  have hpow : Tendsto (fun w : ℝ => w ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  cases arr
  · filter_upwards [primary_product, hpow.eventually_lt_const zero_lt_one,
      eventually_ge_atTop (1 : ℝ)] with w hp hu hw
    simp only [intervalBound, if_true]
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hw (by norm_num)).trans hp.1, hp.2.trans hu.le⟩
  · have hp : 0 < (p₀ / 2) ^ 2 := by positivity
    have hsmall := (isLittleO_log_rpow_rpow_atTop 7
      (show (0 : ℝ) < 1 / 20 by norm_num)).bound hp
    have ht : Tendsto (fun w : ℝ => (p₀ / 2) ^ 2 * w ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul ((p₀ / 2) ^ 2)
    filter_upwards [primary_product, secondary_product, hsmall,
      ht.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with w h₁ h₂ hs hu hw hlog
    have hl : 0 < Real.log w := zero_lt_one.trans_le hlog
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hw.le _)] at hs
    have hCompare : w ^ (-(4 / 5) : ℝ) ≤
        (p₀ / 2) ^ 2 * (Real.log w) ^ (-(7 : ℝ)) * w ^ (-(3 / 4) : ℝ) := by
      rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      calc
        _ ≤ w ^ (-(4 / 5) : ℝ) * ((p₀ / 2) ^ 2 * w ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hw.le _)
        _ = (p₀ / 2) ^ 2 * w ^ (-(3 / 4) : ℝ) := by
          rw [← mul_left_comm ((p₀ / 2) ^ 2), ← Real.rpow_add hw]
          norm_num
    simp only [intervalBound, reduceCtorEq, if_false]
    constructor
    · exact hCompare.trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left h₂.1 hp.le) h₁.1
        (Real.rpow_nonneg hw.le _) (mul_nonneg hp.le (le_trans (Real.rpow_nonneg hl.le _) h₂.1))
    · calc
        _ ≤ ((p₀ / 2) ^ 2 * 1) * w ^ (-(1 / 2) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₂.2 hp.le) h₁.2
            (le_trans (Real.rpow_nonneg hw.le _) h₁.1) (by positivity)
        _ ≤ 1 := by simpa only [mul_one] using hu.le

end LuceCycles.TwoPaths.InitialLaw
