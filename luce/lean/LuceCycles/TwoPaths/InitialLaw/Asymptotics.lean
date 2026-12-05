-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.InitialLaw.Scales
import LuceCycles.TwoPaths.InitialLaw.IntervalProducts
import LuceCycles.TwoPaths.InitialLaw.StartingCuts

open Filter
open scoped Topology

namespace LuceCycles.TwoPaths.InitialLaw

/-- Step 7 with the exact stop probability bound from Step 6. -/
theorem exact_interval_accumulation (arr : Arrangement) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (fun w : ℝ => ((windowLength w / intervalLength arr w : ℕ) / 2 - 3 : ℝ) *
      intervalBound arr p₀ w (primaryLength w) (secondaryLength arr w)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (scaled_start_count arr)
  filter_upwards [interval_product_bounds arr hp₀, (scaled_start_count arr).eventually_ge_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with w hδ hg hw
  have hrate : 0 < w ^ (-(4 / 5) : ℝ) := Real.rpow_pos_of_pos hw _
  have hnonneg : 0 ≤ ((windowLength w / intervalLength arr w : ℕ) / 2 - 3 : ℝ) := by
    apply le_of_mul_le_mul_right _ hrate
    simpa only [zero_mul] using hg
  exact mul_le_mul_of_nonneg_left hδ.1 hnonneg

/-- The critical-window estimates used in Steps 3 through 7. -/
theorem critical_window_estimates : TwoPathsAsymptotics := by
  intro K B₁ p₀ hK _hB₁ hp₀ d c arr hwin
  obtain ⟨hw, hsize⟩ := critical_width_and_size hwin
  refine ⟨hw, hsize, window_length_ratio.comp hw, (separation_ratio hK).comp hw, ?_,
    hw.eventually (interval_product_bounds arr hp₀), (scaled_start_count arr).comp hw, ?_⟩
  · exact (merger_error_limit arr hp₀ window_length_ratio (separation_ratio hK)).comp hw
  · filter_upwards [hw.eventually (early_starts_eventually arr B₁)] with k hk
    intro s₂ hrange
    let R := windowR K (d (k + 1))
    let N := windowLength (width (d (k + 1)))
    have h := (hrange ((s₂ : ℤ) - R - N) le_rfl (by omega)).1
    have hlow : 0 ≤ (s₂ : ℤ) - R - N := by
      cases arr <;> simp only [reduceCtorEq, if_true, if_false] at h <;> omega
    have hcheck : N ≤ s₂ - R := by omega
    let w := width (d (k + 1))
    change (((startCuts (s₂ - R) N (intervalLength arr w)).flatMap
      (fun j : ℕ => [(j : ℝ)])).filter
        (fun j : ℝ => decide (j - primaryLength w < B₁ * w))).length ≤ 3
    rw [← List.map_eq_flatMap, List.filter_map, List.length_map]
    exact (hk (s₂ - R) N hcheck).trans (by decide : (1 : ℕ) ≤ 3)

end LuceCycles.TwoPaths.InitialLaw
