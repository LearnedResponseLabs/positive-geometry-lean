-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.TwoPaths.Targets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace LuceCycles.TwoPaths.InitialLaw

private theorem interval_length_cap (arr : Arrangement) :
    ∀ᶠ w : ℝ in atTop, 0 < intervalLength arr w ∧
      (intervalLength arr w : ℝ) ≤ 6 * w ^ (21 / 20 : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hlog] with w hw hl hlog
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hlog_pos : 0 < Real.log w := zero_lt_one.trans_le hl
  have hlog₀ : 0 ≤ Real.log w := hlog_pos.le
  simp only [Real.norm_of_nonneg hlog₀, Real.norm_of_nonneg (Real.rpow_nonneg hw₀.le _),
    one_mul] at hlog
  have hwl : 1 ≤ w * Real.log w := hw.trans (le_mul_of_one_le_right hw₀.le hl)
  have hM₁ : (primaryLength w : ℝ) ≤ 2 * (w * Real.log w) := by
    have h := Nat.ceil_lt_add_one
      (show 0 ≤ (2 / 3 : ℝ) * w * Real.log w by positivity)
    unfold primaryLength
    linarith
  have hM₂ : (secondaryLength arr w : ℝ) ≤ 4 * (w * Real.log w) := by
    cases arr
    · simp only [secondaryLength, if_true, Nat.cast_zero]
      linarith
    · have hlog₂ := Real.log_nonneg hl
      have hll : Real.log (Real.log w) ≤ Real.log w := Real.log_le_self hlog₀
      have h := Nat.ceil_lt_add_one
        (show 0 ≤ 3 * w * Real.log (Real.log w) by positivity)
      have hmul := mul_le_mul_of_nonneg_left hll (show 0 ≤ 3 * w by positivity)
      simp only [secondaryLength, reduceCtorEq, if_false]
      linarith
  constructor
  · have hP : (0 : ℝ) < (primaryLength w : ℝ) :=
      (show (0 : ℝ) < (2 / 3 : ℝ) * w * Real.log w by positivity).trans_le (Nat.le_ceil _)
    have h : 0 < primaryLength w := by exact_mod_cast hP
    unfold intervalLength
    omega
  · rw [intervalLength, Nat.cast_add]
    calc
      _ ≤ 6 * (w * Real.log w) := by linarith
      _ ≤ 6 * (w * w ^ (1 / 20 : ℝ)) := by gcongr
      _ = _ := by
        congr 1
        rw [mul_comm w, ← Real.rpow_add_one hw₀.ne']
        norm_num

/-- The number of complete intervals grows fast enough for the common stop rate. -/
theorem scaled_start_count (arr : Arrangement) :
    Tendsto (fun w : ℝ => ((windowLength w / intervalLength arr w : ℕ) / 2 - 3 : ℝ) *
      w ^ (-(4 / 5) : ℝ)) atTop atTop := by
  have hInf := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ (hInf.const_mul_atTop (show (0 : ℝ) < 1 / 48 by norm_num))
  have hN := tendsto_rpow_atTop (show (0 : ℝ) < 19 / 10 by norm_num)
  have hQ := tendsto_rpow_atTop (show (0 : ℝ) < 17 / 20 by norm_num)
  filter_upwards [interval_length_cap arr, hN.eventually_ge_atTop 2, hQ.eventually_ge_atTop 168,
    eventually_gt_atTop (0 : ℝ)] with w hL hN hQ hw
  let N := windowLength w
  let L := intervalLength arr w
  let q := N / L
  have hNfloor : w ^ (19 / 10 : ℝ) / 2 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one (w ^ (19 / 10 : ℝ))
    change w ^ (19 / 10 : ℝ) < (N : ℝ) + 1 at h
    linarith
  have hdiv : (N : ℝ) ≤ (L : ℝ) * ((q : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N hL.1).le
  have hunit : 0 < 6 * w ^ (21 / 20 : ℝ) := by positivity
  have hq : (1 / 12 : ℝ) * w ^ (17 / 20 : ℝ) ≤ (q : ℝ) + 1 := by
    apply le_of_mul_le_mul_right _ hunit
    calc
      ((1 / 12 : ℝ) * w ^ (17 / 20 : ℝ)) * (6 * w ^ (21 / 20 : ℝ)) =
          w ^ (19 / 10 : ℝ) / 2 := by
        rw [show (19 / 10 : ℝ) = 17 / 20 + 21 / 20 by norm_num, Real.rpow_add hw]
        ring
      _ ≤ (N : ℝ) := hNfloor
      _ ≤ (L : ℝ) * ((q : ℝ) + 1) := hdiv
      _ ≤ ((q : ℝ) + 1) * (6 * w ^ (21 / 20 : ℝ)) := by
        rw [mul_comm (↑L : ℝ)]
        exact mul_le_mul_of_nonneg_left hL.2 (by positivity)
  have hgood : (1 / 48 : ℝ) * w ^ (17 / 20 : ℝ) ≤ (q : ℝ) / 2 - 3 := by linarith
  calc
    (1 / 48 : ℝ) * w ^ (1 / 20 : ℝ) =
        ((1 / 48 : ℝ) * w ^ (17 / 20 : ℝ)) * w ^ (-(4 / 5) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hw]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hgood (Real.rpow_nonneg hw.le _)

private theorem nodup_singleton_length {l : List ℕ} (hl : l.Nodup) {k : ℕ}
    (hk : ∀ i ∈ l, i = k) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons i tail =>
    have hi : i = k := hk i (by simp)
    cases tail with
    | nil => simp
    | cons j tail =>
      have hj : j = k := hk j (by simp)
      have hj' : j ≠ i := fun h => (List.nodup_cons.mp hl).1 (by simp [h])
      exact (hj' (hj.trans hi.symm)).elim

/-- Among the complete intervals, at most one start can lie below the specified lower bound. -/
theorem low_start_count {checkpoint N L M : ℕ} {threshold : ℝ}
    (hcheck : N ≤ checkpoint) (hband : (M : ℝ) + threshold ≤ 2 * (L : ℝ)) :
    ((startCuts checkpoint N L).filter (fun j : ℕ => decide ((j : ℝ) - M < threshold))).length ≤ 1 := by
  let q := N / L
  let p := fun i : ℕ => decide (((checkpoint - i * L : ℕ) : ℝ) - M < threshold)
  rw [startCuts, List.filter_map, List.length_map]
  change ((List.range q).filter p).length ≤ 1
  apply nodup_singleton_length (List.nodup_range.filter p) (k := q - 1)
  intro i hi
  rcases List.mem_filter.mp hi with ⟨hi, hp⟩
  have hq := List.mem_range.mp hi
  have hlow : ((checkpoint - i * L : ℕ) : ℝ) - M < threshold := of_decide_eq_true hp
  have hlt : checkpoint - i * L < 2 * L := by
    have hlt' : ((checkpoint - i * L : ℕ) : ℝ) < 2 * (L : ℝ) := by linarith
    exact_mod_cast hlt'
  have hN : q * L ≤ N := Nat.div_mul_le_self N L
  have hnot : ¬ i + 2 ≤ q := by
    intro hiq
    have h := (Nat.mul_le_mul_right L hiq).trans (hN.trans hcheck)
    rw [Nat.add_mul] at h
    omega
  omega

theorem early_starts_eventually (arr : Arrangement) (B₁ : ℝ) :
    ∀ᶠ w : ℝ in atTop, ∀ checkpoint N : ℕ, N ≤ checkpoint →
      ((startCuts checkpoint N (intervalLength arr w)).filter
        (fun j : ℕ => decide ((j : ℝ) - primaryLength w < B₁ * w))).length ≤ 1 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 / 2 * B₁)] with w hw hlog
  have hM : B₁ * w ≤ (primaryLength w : ℝ) := calc
    _ ≤ (2 / 3 : ℝ) * w * Real.log w := by
      have h := mul_le_mul_of_nonneg_left hlog hw
      linarith
    _ ≤ _ := Nat.le_ceil _
  intro checkpoint N hcheck
  apply low_start_count hcheck
  rw [intervalLength, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) (secondaryLength arr w)]

end LuceCycles.TwoPaths.InitialLaw
