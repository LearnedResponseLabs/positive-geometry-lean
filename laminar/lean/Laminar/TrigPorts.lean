/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.TrigDefs
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! The two trigonometric statements of the first Laminar tranche, with their proofs unchanged. -/

namespace Laminar

theorem consecutive_sine_ratio (N : ℕ) (hN : 2 ≤ N) :
    consecutiveSineRatio N = cyclicValue N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < Real.pi / N := div_pos Real.pi_pos (by linarith)
  have hxpi : Real.pi / N < Real.pi := by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < N)).mpr
    nlinarith [Real.pi_pos]
  have hs := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx hxpi)
  unfold consecutiveSineRatio cyclicValue
  rw [Real.sin_two_mul]
  field_simp
  ring

theorem cyclic_value_irrational (N : ℕ) (hN : 7 ≤ N) :
    Irrational (cyclicValue N) := by
  have hn : (7 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  have htpos : 0 < 2 * (Real.pi / N) := by positivity
  have htlt : 2 * (Real.pi / N) < Real.pi / 3 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    have h : Real.pi / N < Real.pi / 6 := by
      apply (div_lt_div_iff₀ hnp (by norm_num : (0 : ℝ) < 6)).mpr
      nlinarith [Real.pi_pos]
    linarith
  have hlo : (1 : ℝ) / 2 < Real.cos (2 * (Real.pi / N)) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt htpos)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) htlt
    simpa only [Real.cos_pi_div_three] using this
  have hhi : Real.cos (2 * (Real.pi / N)) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
      (by linarith [Real.pi_pos] : 2 * (Real.pi / N) ≤ Real.pi) htpos
    simpa only [Real.cos_zero] using this
  rintro ⟨q, hq⟩
  have hcos : ∃ r : ℚ, Real.cos (2 * (Real.pi / N)) = r := by
    refine ⟨(q - 2) / 2, ?_⟩
    push_cast
    have hc := Real.cos_two_mul (Real.pi / N)
    unfold cyclicValue at hq
    linarith
  have hangle : ∃ r : ℚ, 2 * (Real.pi / N) = r * Real.pi := by
    refine ⟨2 / N, ?_⟩
    push_cast
    ring
  rcases niven hangle hcos with h | h | h | h | h <;>
    (try simp only [Set.mem_singleton_iff] at h) <;> linarith

end Laminar
