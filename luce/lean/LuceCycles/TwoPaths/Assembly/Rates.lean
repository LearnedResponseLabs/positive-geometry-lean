-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.InitialLaw.Proofs

open Filter
open scoped Topology

namespace LuceCycles.TwoPaths.Assembly

theorem eventually_large_radius {w : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ k in atTop, 2 ≤ (⌈K * w k * Real.log (w k)⌉₊ : ℕ) := by
  filter_upwards [hw.eventually_ge_atTop (2 / K),
    (Real.tendsto_log_atTop.comp hw).eventually_ge_atTop 1] with k hwk hlog
  have hmul : 2 ≤ K * w k := by
    have h := (div_le_iff₀ hK).mp hwk
    simpa [mul_comm] using h
  have hle : (2 : ℝ) ≤ K * w k * Real.log (w k) := by
    calc
      2 ≤ K * w k := hmul
      _ = K * w k * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by linarith)
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- The exponential bound for the survival power in Step 7, lines 3542–3549. -/
theorem survival_power_le {δ η a : ℝ} (hη : 0 ≤ η) (hδη : η ≤ δ) (hδ : δ ≤ 1)
    {g : ℕ} (hg : a ≤ (g : ℝ)) :
    (1 - δ) ^ g ≤ Real.exp (-(a * η)) := by
  calc
    (1 - δ) ^ g ≤ (Real.exp (-η)) ^ g :=
      pow_le_pow_left₀ (sub_nonneg.mpr hδ)
        ((sub_le_sub_left hδη 1).trans (Real.one_sub_le_exp_neg η)) _
    _ = Real.exp ((g : ℝ) * -η) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(a * η)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hg hη
      linarith only [h, mul_neg (g : ℝ) η]

theorem merger_bound_nonnegative (arr : Arrangement) {p₀ w : ℝ}
    (hp : 0 < p₀) (hw : 0 < w) (N R : ℕ) : 0 ≤ mergerBound arr p₀ w N R := by
  cases arr <;> simp only [mergerBound, ↓reduceIte] <;> positivity

end LuceCycles.TwoPaths.Assembly
