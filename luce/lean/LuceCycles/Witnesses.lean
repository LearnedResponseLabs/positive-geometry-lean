-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Profiles
import LuceCycles.Defs.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace LuceCycles.Witnesses

/-- Theorem 2.1. A sample in the finite range. -/
theorem scale_hypotheses :
    ∃ (_a : Arrangement) (n : ℕ) (d : ℝ), 0 < n ∧ slopeRange d ∧ Nonempty (Fin n) := by
  exact ⟨.fastFirst, 1, 1, by decide, ⟨zero_lt_one, le_rfl⟩, ⟨0⟩⟩

/-- Theorem 2.2. Positive slopes `1/n` give `n dₙ² → 0`. -/
theorem pd_hypotheses :
    ∃ d : ℕ → ℝ, slopeSequence d ∧ Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 0) := by
  refine ⟨fun n => 1 / (n : ℝ), ?_, ?_⟩
  · intro n hn
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_one (by positivity)).mpr h⟩
  · have he (k : ℕ) :
        positiveSizes (scaleAt (fun n => 1 / (n : ℝ))) k = 1 / ((k : ℝ) + 1) := by
      simp only [positiveSizes, scaleAt, Nat.cast_add, Nat.cast_one]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [show positiveSizes (scaleAt (fun n => 1 / (n : ℝ))) = _ from funext he]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))

private theorem oneSlopes : slopeSequence (fun _ => 1) :=
  fun _ _ => ⟨zero_lt_one, le_rfl⟩

private theorem oneAbove : AboveThreshold (fun _ => 1) := by
  have hs : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  unfold AboveThreshold
  convert (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs using 1
  funext k
  simp [positiveSizes, scaleAt]

/-- Theorem 2.3. Positive ε and slope, and a sequence above the threshold. -/
theorem micro_hypotheses :
    (∃ (n : ℕ) (d ε : ℝ), 0 < n ∧ slopeRange d ∧ 0 < ε) ∧
    (∃ d : ℕ → ℝ, slopeSequence d ∧ AboveThreshold d) := by
  exact ⟨⟨1, 1, 1, by decide, ⟨zero_lt_one, le_rfl⟩, zero_lt_one⟩, ⟨_, oneSlopes, oneAbove⟩⟩

/-- Theorem 2.4. Positive fixed slope and arbitrarily small fixed slopes. -/
theorem odd_hypotheses :
    slopeRange 1 ∧ (∀ dStar : ℝ, 0 < dStar → ∃ d : ℝ, slopeRange d ∧ d ≤ dStar) ∧
      ∃ d : ℕ → ℝ, slopeSequence d ∧ AboveThreshold d := by
  refine ⟨⟨zero_lt_one, le_rfl⟩, ?_, ⟨_, oneSlopes, oneAbove⟩⟩
  intro dStar h
  exact ⟨min 1 dStar, ⟨lt_min zero_lt_one h, min_le_left _ _⟩, min_le_right _ _⟩

/-- Theorem 2.5. Unit slope is admissible with the fast labels last. -/
theorem parity_hypotheses : slopeRange 1 := ⟨zero_lt_one, le_rfl⟩

/-- Theorem 2.8. Slopes `1/√n` realize the window parameter one. -/
theorem window_hypotheses :
    ∃ (c : ℝ) (d : ℕ → ℝ), 0 < c ∧ slopeSequence d ∧
      Tendsto (positiveSizes (scaleAt d)) atTop (𝓝 (c ^ 2)) := by
  refine ⟨1, fun n => (Real.sqrt n)⁻¹, zero_lt_one, ?_, ?_⟩
  · intro n hn
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt h
    exact ⟨by positivity, inv_le_one_of_one_le₀ h₁⟩
  · have he (k : ℕ) :
        positiveSizes (scaleAt (fun n => (Real.sqrt n)⁻¹)) k = 1 := by
      simp only [positiveSizes, scaleAt, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_inv_cancel₀ (by positivity)
    rw [show positiveSizes (scaleAt (fun n => (Real.sqrt n)⁻¹)) = _ from funext he, one_pow]
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

/-- Theorem 2.10. The same critical slope sequence works for either arrangement. -/
theorem nodust_hypotheses : ∃ (c : ℝ) (d : ℕ → ℝ), InCriticalWindow d c := by
  exact window_hypotheses

/-- Theorem 2.11. The finite range contains a marked sample with `x ≥ 1`. -/
theorem tail_hypotheses :
    ∃ (_a : Arrangement) (n : ℕ) (d x : ℝ),
      0 < n ∧ slopeRange d ∧ Nonempty (Fin n) ∧ 1 ≤ x := by
  exact ⟨.fastFirst, 1, 1, 1, by decide, ⟨zero_lt_one, le_rfl⟩, ⟨0⟩, le_rfl⟩

/-- Theorem 2.12. Unit slope is above threshold and exceeds every permitted lower bound. -/
theorem largest_hypotheses :
    ∃ d : ℕ → ℝ, slopeSequence d ∧ AboveThreshold d ∧
      ∀ d₀ : ℝ, slopeRange d₀ → ∀ n : ℕ, 0 < n → d₀ ≤ d n := by
  exact ⟨_, oneSlopes, oneAbove, fun _ h _ _ => h.2⟩

/-- TV note, Theorem 2.1. Zero scores and zero temperature realize the finite endpoint. -/
theorem tv_hypotheses :
    ∃ (a : (k : ℕ) → Fin (k + 1) → ℝ) (β : ℕ → ℝ) (v lam : ℝ),
      (∀ k i, a k i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, 0 < n → 0 ≤ β n) ∧
      v ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ 0 ≤ lam ∧
      Tendsto (fun k => scoreVariance (a k)) atTop (𝓝 v) ∧
      Tendsto (positiveSizes (tvScale β)) atTop (𝓝 lam) := by
  exact ⟨fun _ _ => 0, fun _ => 0, 0, 0,
    by simp, by simp, by norm_num, le_rfl,
    by simp [scoreVariance, scoreMean],
    by
      change Tendsto (fun k : ℕ => tvScale (fun _ => 0) (k + 1)) atTop (𝓝 0)
      simp [tvScale]⟩

/-- TV note, Theorem 3.1. A positive fixed slope. -/
theorem exc_hypotheses : ∃ d : ℝ, 0 < d := ⟨1, zero_lt_one⟩

end LuceCycles.Witnesses
