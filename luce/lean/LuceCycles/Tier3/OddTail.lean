-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.ComparisonTails
import LuceCycles.Tier3.Odd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory
open scoped Topology

namespace LuceCycles.Tier3

private theorem measureReal_atom_series {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    Summable (S.indicator fun x => μ.real {x}) ∧
      μ.real S = ∑' x, S.indicator (fun p => μ.real {p}) x := by
  classical
  have hS := (Set.to_countable S).measurableSet
  have hs : (∑' x, S.indicator (fun p => μ {p}) x) ≠ ⊤ := by
    rw [Measure.tsum_indicator_apply_singleton μ S hS]
    exact measure_ne_top _ _
  have htop (x : α) : S.indicator (fun p => μ {p}) x ≠ ⊤ := by
    by_cases hx : x ∈ S <;> simp [hx, measure_ne_top]
  have hp : (fun x => (S.indicator (fun p => μ {p}) x).toReal) =
      S.indicator (fun p => μ.real {p}) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx, measureReal_def]
  constructor
  · rw [← hp]
    exact ENNReal.summable_toReal hs
  · rw [← hp, ← ENNReal.tsum_toReal_eq htop, Measure.tsum_indicator_apply_singleton μ S hS]
    rfl

private theorem odd_event_le_tv (ν μ : Measure (ℕ × ℕ))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (S : Set (ℕ × ℕ)) :
    chance μ S ≤ chance ν S + 2 * oddStatisticsTV ν μ := by
  classical
  have hν := measureReal_atom_series ν S
  have hμ := measureReal_atom_series μ S
  have h₁ : Summable (fun p : ℕ × ℕ => ν.real {p}) := by
    simpa using (measureReal_atom_series ν Set.univ).1
  have h₂ : Summable (fun p : ℕ × ℕ => μ.real {p}) := by
    simpa using (measureReal_atom_series μ Set.univ).1
  have hAbs : Summable (fun p : ℕ × ℕ => |ν.real {p} - μ.real {p}|) :=
    (h₁.sub h₂).abs
  unfold chance oddStatisticsTV
  rw [hμ.2, hν.2]
  simp only [chance]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← hν.1.tsum_add hAbs]
  apply hμ.1.tsum_le_tsum _ (hν.1.add hAbs)
  intro p
  by_cases hp : p ∈ S
  · simp only [Set.indicator_of_mem hp]
    linarith [neg_abs_le (ν.real {p} - μ.real {p})]
  · simpa only [Set.indicator_of_notMem hp, zero_add] using
      abs_nonneg (ν.real {p} - μ.real {p})

private theorem chance_of_tv_limit (ν : ℕ → Measure (ℕ × ℕ)) (μ : Measure (ℕ × ℕ))
    [∀ i, IsFiniteMeasure (ν i)] [IsFiniteMeasure μ]
    (hTV : Tendsto (fun k => oddStatisticsTV (ν k) μ) atTop (𝓝 0))
    (E : Set (ℕ × ℕ)) (B : ℝ) (hB : ∀ k, chance (ν k) E ≤ B) :
    chance μ E ≤ B := by
  have hLim : Tendsto (fun k => B + 2 * oddStatisticsTV (ν k) μ) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add (hTV.const_mul 2)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLim fun k =>
    (odd_event_le_tv (ν k) μ E).trans (add_le_add_left (hB k) _)

private theorem moments_of_tail (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ]
    {w a C : ℝ} (hw : 0 < w) (ha : 0 < a) (_hC : 0 < C)
    (hTail : ∀ x ≥ (1 : ℝ), chance μ {p | x * w < (p.2 : ℝ)} ≤ C * Real.exp (-a * x))
    (hSupp : ∀ᵐ p ∂μ, p.1 ≤ p.2)
    (k l : ℕ) : Integrable (fun p : ℕ × ℕ => (p.1 : ℝ) ^ k * (p.2 : ℝ) ^ l) μ := by
  let ν := μ.map (Prod.snd : ℕ × ℕ → ℕ)
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  let b := a / w
  let D := max (Real.exp (b * (w + 1))) (C * Real.exp b)
  have hb : 0 < b := div_pos ha hw
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hatom (t : ℕ) : chance ν {t} ≤ D * Real.exp (-b * t) := by
    by_cases ht : (t : ℝ) ≤ w + 1
    · have he : 1 ≤ Real.exp (b * (w + 1)) * Real.exp (-b * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      exact (Tier1.chance_le_one _ _).trans (he.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · let x := ((t : ℝ) - 1) / w
      have hx : 1 ≤ x := (le_div_iff₀ hw).mpr (by linarith [lt_of_not_ge ht])
      have he : x * w = (t : ℝ) - 1 := div_mul_cancel₀ _ hw.ne'
      have hSub : (Prod.snd : ℕ × ℕ → ℕ) ⁻¹' {t} ⊆ {p | x * w < (p.2 : ℝ)} := by
        intro p hp
        have h : p.2 = t := hp
        rw [show p ∈ {p : ℕ × ℕ | x * w < (p.2 : ℝ)} ↔ x * w < (p.2 : ℝ) from Iff.rfl,
          he, h]
        linarith
      have hExp : -a * x = b + -b * t := by dsimp [x, b]; ring
      dsimp only [ν]
      rw [chance_map_discrete]
      calc
        _ ≤ C * Real.exp (-a * x) := (Tier1.chance_mono μ hSub).trans (hTail x hx)
        _ ≤ _ := by
          rw [hExp, Real.exp_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hPower : Integrable (fun t : ℕ => (t : ℝ) ^ (k + l)) ν := by
    rw [← Measure.sum_smul_dirac ν]
    apply integrable_sum_dirac (fun _ => measure_ne_top _ _)
    apply ((Real.summable_pow_mul_exp_neg_nat_mul (k + l) hb).mul_left D).of_nonneg_of_le
    · intro t
      positivity
    · intro t
      have h := mul_le_mul_of_nonneg_right (hatom t) (show 0 ≤ (t : ℝ) ^ (k + l) by positivity)
      simpa only [chance, measureReal_def, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) ^ (k + l)),
        mul_left_comm, mul_comm, mul_assoc] using h
  have hPow := hPower.comp_measurable measurable_snd
  apply hPow.mono' Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [hSupp] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Function.comp_apply, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) k) (by positivity)

theorem odd_tail_from_parity : Statements.lem_directional → Statements.lem_bounded_tails →
    Statements.lem_comparison → Statements.thm_parity → Statements.cor_odd_tail := by
  intro hDir hBounded hCompare hParity
  obtain ⟨a, C, ha, hC, _, hTail⟩ := tails_from_comparison hDir hBounded hCompare
  refine ⟨a, C, ha, hC, hTail, fun d odd hd => ?_⟩
  obtain ⟨_, _, _, _, hp⟩ := hParity
  obtain ⟨μOdd, μEven, hOdd, hEven, hTV, _, _, hLaw, _, _⟩ := hp d hd
  let ν (k : ℕ) := (permLaw (paritySize odd k) .fastLast d).map oddStatistics
  let μ := parityLimitLaw odd d
  have hEq := hLaw.2 odd
  letI : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← hEq]
    cases odd <;> assumption
  letI (k : ℕ) : IsProbabilityMeasure (ν k) :=
    Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  have hLim : Tendsto (fun k => oddStatisticsTV (ν k) μ) atTop (𝓝 0) := by
    dsimp only [μ]
    rw [← hEq]
    exact hTV odd
  have hstat (x : ℝ) (hx : 1 ≤ x) :
      chance μ {p | x * (d ^ 2)⁻¹ < (p.2 : ℝ)} ≤ C * Real.exp (-a * x) := by
    apply chance_of_tv_limit ν μ hLim
    intro k
    dsimp only [ν]
    rw [chance_map_discrete]
    have hn : 0 < paritySize odd k := by cases odd <;> simp [paritySize]
    exact hTail _ d x hn hd hx
  refine ⟨hstat, ?_⟩
  have hzero (j : ℕ) : chance (ν j) {p | ¬ p.1 ≤ p.2} ≤ 0 := by
    dsimp only [ν]
    rw [chance_map_discrete, show oddStatistics ⁻¹' {p : ℕ × ℕ | ¬ p.1 ≤ p.2} = ∅ from ?_]
    · simp [chance]
    · ext σ
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact oddCycles_le_oddPoints σ
  have hs : ∀ᵐ p ∂μ, p.1 ≤ p.2 := by
    rw [ae_iff]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (chance_of_tv_limit ν μ hLim _ 0 hzero) (Tier1.chance_nonneg _ _))
  exact moments_of_tail μ (inv_pos.mpr (sq_pos_of_pos hd.1)) ha hC hstat hs

end LuceCycles.Tier3
