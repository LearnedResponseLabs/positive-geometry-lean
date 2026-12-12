/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.ExtensionsUniversalTriangle

noncomputable section
namespace Conj43

lemma universal_norm_opposite (x : ℝ) :
    euclidNorm ![x, 0, -x] = Real.sqrt 2 * |x| := by
  unfold euclidNorm
  rw [Fin.sum_univ_three]
  change Real.sqrt (x ^ 2 + 0 ^ 2 + (-x) ^ 2) = _
  rw [show x ^ 2 + 0 ^ 2 + (-x) ^ 2 = 2 * (x * x) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul_self_eq_abs]

theorem triangle_inverse_order_pair (ε : ℝ) (hε : 0 < ε) (hε6 : ε ≤ Real.pi / 6) :
    (![0, ε, Real.pi / 3 + ε] : Fin 3 → ℝ) ∈ marginSet triangleBAP ε ∧
    (![0, ε, 2 * Real.pi / 3 + ε] : Fin 3 → ℝ) ∈ marginSet triangleBAP ε ∧
    quotNorm triangleBAP (![0, ε, Real.pi / 3 + ε] - ![0, ε, 2 * Real.pi / 3 + ε]) =
      Real.pi / 3 * Real.sqrt (2 / 3) ∧
    euclidNorm (necklaceGradient triangleBAP ![0, ε, Real.pi / 3 + ε] -
        necklaceGradient triangleBAP ![0, ε, 2 * Real.pi / 3 + ε]) =
      Real.sqrt 2 * Real.log (Real.sin (Real.pi / 3 + ε) / Real.sin (Real.pi / 3 - ε)) := by
  refine ⟨(universal_triangle_margin _ _ _).mpr ⟨le_rfl, by linarith, by linarith⟩,
    (universal_triangle_margin _ _ _).mpr ⟨le_rfl, by linarith, by linarith⟩, ?_, ?_⟩
  · have hv : (![0, ε, Real.pi / 3 + ε] - ![0, ε, 2 * Real.pi / 3 + ε] : Fin 3 → ℝ) =
        ![0, 0, -(Real.pi / 3)] := by
      ext i
      fin_cases i <;> simp [Pi.sub_apply] ; ring
    rw [hv, universal_triangle_quot]
    unfold euclidNorm
    rw [Fin.sum_univ_three]
    change Real.sqrt ((0 - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2 +
      (0 - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2 +
      (-(Real.pi / 3) - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2) = _
    rw [show (0 - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2 +
        (0 - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2 +
        (-(Real.pi / 3) - (0 + 0 + -(Real.pi / 3)) / 3) ^ 2 =
        (Real.pi / 3 * (Real.pi / 3)) * (2 / 3) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  · let plus := Real.sin (Real.pi / 3 + ε)
    let minus := Real.sin (Real.pi / 3 - ε)
    have hp : 0 < plus := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    have hm : 0 < minus := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    have hp₁ : Real.sin (Real.pi - (Real.pi / 3 + ε)) = plus := Real.sin_pi_sub _
    have hp₂ : Real.sin (Real.pi - (2 * Real.pi / 3 + ε)) = minus := by
      congr 1
      ring
    have hp₃ : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    have hlog : Real.log (plus / minus) = Real.log plus - Real.log minus :=
      Real.log_div hp.ne' hm.ne'
    have hlog₀ : 0 ≤ Real.log (plus / minus) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hm).mpr
      rw [one_mul]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
    rw [universal_triangle_grad, universal_triangle_grad,
      show Real.pi / 3 + ε - ε = Real.pi / 3 by ring,
      show 2 * Real.pi / 3 + ε - ε = 2 * Real.pi / 3 by ring, hp₁, hp₂, hp₃]
    change euclidNorm _ = Real.sqrt 2 * Real.log (plus / minus)
    have hg : (![Real.log plus - Real.log (Real.sin ε),
          Real.log (Real.sin ε) - Real.log (Real.sin (Real.pi / 3)),
          Real.log (Real.sin (Real.pi / 3)) - Real.log plus] -
        ![Real.log minus - Real.log (Real.sin ε),
          Real.log (Real.sin ε) - Real.log (Real.sin (Real.pi / 3)),
          Real.log (Real.sin (Real.pi / 3)) - Real.log minus] : Fin 3 → ℝ) =
        ![Real.log (plus / minus), 0, -Real.log (plus / minus)] := by
      ext i
      fin_cases i <;> simp [Pi.sub_apply, hlog]
    rw [hg, universal_norm_opposite, abs_of_nonneg hlog₀]

theorem triangle_not_uniformly_continuous :
    ∃ D > 0, ∀ ε > 0, ∃ θ θ' : Fin 3 → ℝ, Admissible triangleBAP θ ∧ Admissible triangleBAP θ' ∧
      euclidNorm (necklaceGradient triangleBAP θ - necklaceGradient triangleBAP θ') < ε ∧
      D ≤ quotNorm triangleBAP (θ - θ') := by
  refine ⟨Real.pi / 3 * Real.sqrt (2 / 3), by positivity, ?_⟩
  intro ε hε
  let f : ℝ → ℝ := fun t =>
    Real.sqrt 2 * Real.log (Real.sin (Real.pi / 3 + t) / Real.sin (Real.pi / 3 - t))
  have hf₀ : f 0 = 0 := by simp [f]
  have hf : ContinuousAt f 0 := by
    have hd : ContinuousAt (fun t : ℝ => Real.sin (Real.pi / 3 + t) /
        Real.sin (Real.pi / 3 - t)) 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).div
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.sub continuousAt_id))
        (by simp)
    exact continuousAt_const.mul
      ((Real.continuousAt_log (by simp)).comp hd)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hf ε hε
  let t := min (r / 2) (Real.pi / 6)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht6 : t ≤ Real.pi / 6 := min_le_right _ _
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have hsmall := hnear (show dist t 0 < r by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
  rw [hf₀, Real.dist_eq, sub_zero] at hsmall
  obtain ⟨h1, h2, hq, hg⟩ := triangle_inverse_order_pair t ht ht6
  refine ⟨_, _, universal_triangle_admissible _ _ _ ht h1,
    universal_triangle_admissible _ _ _ ht h2, ?_, hq.ge⟩
  rw [hg]
  exact (le_abs_self (f t)).trans_lt hsmall

end Conj43
