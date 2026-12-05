-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.Targets
import LuceCycles.Tier1.CycleFacts

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LuceCycles.Tier1

theorem micro_bound {a A : ℝ} (hscale : scaleBounds a A)
    (arr : Arrangement) (n : ℕ) (d ε : ℝ) (hn : 0 < n) (hd : slopeRange d) (hε : 0 < ε) :
    chance (permLaw n arr d) {σ | ε * n < (largestCycle σ : ℝ)} ≤
      A / (ε ^ 2 * n * d ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < ε * n := mul_pos hε hnR
  have hA : 0 < A := hscale.1.trans_le hscale.2.1
  calc
    _ ≤ (∫ σ, ∑ s : Fin n, (cycleLength σ s : ℝ) ∂permLaw n arr d) / (ε * n) ^ 2 := by
      apply chance_le_integral_div (sq_pos_of_pos ht) Integrable.of_finite
      · intro σ
        positivity
      · intro σ hσ
        have h : ε * n < (largestCycle σ : ℝ) := hσ
        exact (pow_le_pow_left₀ ht.le h.le 2).trans (by exact_mod_cast largest_le_sum_lengths σ)
    _ = (∑ s : Fin n, expectedCycle arr d s) / (ε * n) ^ 2 := by
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      rfl
    _ ≤ (∑ _s : Fin n, A * (d ^ 2)⁻¹) / (ε * n) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro s _
      exact (hscale.2.2 arr n d s hn hd).2.trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd0 := hd.1.ne'
      field_simp

theorem tendsto_chance_zero {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hab : ∀ᶠ k in atTop, a k ≤ b k) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall ha) hab

theorem micro_from_scale : Statements.thm_scale → Statements.thm_micro := by
  intro hscale
  constructor
  · rintro A ⟨a, h⟩
    exact micro_bound h
  · intro d arr hd hAbove ε hε
    obtain ⟨a, A, h⟩ := hscale
    have hscaleLim : Tendsto (fun k => (ε ^ 2) * positiveSizes (scaleAt d) k)
        atTop atTop := hAbove.const_mul_atTop (sq_pos_of_pos hε)
    have hlim : Tendsto (fun k => A * ((ε ^ 2) * positiveSizes (scaleAt d) k)⁻¹)
        atTop (𝓝 0) := by simpa only [mul_zero, Pi.inv_apply] using hscaleLim.inv_tendsto_atTop.const_mul A
    apply tendsto_chance_zero (fun _ => chance_nonneg _ _) hlim
    filter_upwards [] with k
    have hn : 0 < k + 1 := Nat.succ_pos _
    have hnR : 0 < (k : ℝ) + 1 := by positivity
    have hevents :
        {σ : Equiv.Perm (Fin (k + 1)) | ε < |(largestCycle σ : ℝ) / ((k : ℝ) + 1) - 0|} =
          {σ | ε * ((k : ℝ) + 1) < (largestCycle σ : ℝ)} := by
      ext σ
      simp only [Set.mem_setOf_eq, sub_zero,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg (largestCycle σ)) hnR.le),
        lt_div_iff₀ hnR]
    rw [hevents]
    simpa only [pathLaws, positiveSizes, scaleAt, div_eq_mul_inv, mul_assoc, Nat.cast_add, Nat.cast_one] using
      micro_bound h arr (k + 1) (d (k + 1)) ε hn (hd _ hn) hε

theorem largest_tail_bound {a C : ℝ}
    (htail : ∀ (arr : Arrangement) (n : ℕ) (d : ℝ) (s : Fin n) (x : ℝ),
      0 < n → slopeRange d → 1 ≤ x →
      chance (permLaw n arr d) {σ | x * (d ^ 2)⁻¹ < (cycleLength σ s : ℝ)} ≤
        C * Real.exp (-a * x))
    (arr : Arrangement) (n : ℕ) (d x : ℝ) (hn : 0 < n) (hd : slopeRange d) (hx : 1 ≤ x) :
    chance (permLaw n arr d) {σ | x * (d ^ 2)⁻¹ < (largestCycle σ : ℝ)} ≤
      C * ((n : ℝ) * d ^ 2) * Real.exp (-a * x) / x := by
  classical
  let t := x * (d ^ 2)⁻¹
  let E (s : Fin n) : Set (Equiv.Perm (Fin n)) := {σ | t < (cycleLength σ s : ℝ)}
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd0 := hd.1
  have ht : 0 < t := mul_pos hx0 (inv_pos.mpr (sq_pos_of_pos hd0))
  calc
    _ ≤ (∫ σ, ∑ s : Fin n, (E s).indicator (fun _ => (1 : ℝ)) σ ∂permLaw n arr d) / t := by
      apply chance_le_integral_div ht Integrable.of_finite
      · intro σ
        apply Finset.sum_nonneg
        intro s _
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · intro σ hσ
        have hcard := largest_le_long_labels σ ht.le hσ
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter] at hcard
        push_cast at hcard
        simpa only [E, Set.indicator, Set.mem_setOf_eq] using hcard
    _ = (∑ s : Fin n, chance (permLaw n arr d) (E s)) / t := by
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact congrArg (fun y : ℝ => y / t) (Finset.sum_congr rfl
        (fun _ _ => integral_event MeasurableSet.of_discrete))
    _ ≤ (∑ _s : Fin n, C * Real.exp (-a * x)) / t := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun s _ => htail arr n d s x hn hd hx) ht.le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, t]
      field_simp

theorem largest_a_from_tail : Statements.thm_tail → thm_largest_a := by
  rintro ⟨a, C, ha, hC, htail⟩
  let B : ℝ := 2 / a
  have hB : 0 < B := div_pos (by norm_num) ha
  refine ⟨B, fun d arr hd hAbove => ?_⟩
  let z k := positiveSizes (scaleAt d) k
  have hz (k : ℕ) : 0 < z k := by
    change 0 < ((k + 1 : ℕ) : ℝ) * (d (k + 1)) ^ 2
    exact mul_pos (by positivity) (sq_pos_of_pos (hd _ (Nat.succ_pos _)).1)
  have hlog := Real.tendsto_log_atTop.comp hAbove
  have hx : ∀ᶠ k in atTop, 1 ≤ B * Real.log (z k) :=
    (hlog.const_mul_atTop hB).eventually_ge_atTop 1
  have hsmall : Tendsto (fun k => chance (pathLaws arr d k)
      {σ | B * largestScale (k + 1) (d (k + 1)) < (largestCycle σ : ℝ)}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => C * (z k)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Pi.inv_apply] using hAbove.inv_tendsto_atTop.const_mul C
    apply tendsto_chance_zero (fun _ => chance_nonneg _ _) hlim
    filter_upwards [hx] with k hk
    have hExp : Real.exp (-a * (B * Real.log (z k))) = (z k)⁻¹ * (z k)⁻¹ := by
      have he : -a * (B * Real.log (z k)) = -Real.log (z k) + -Real.log (z k) := by
        dsimp [B]
        field_simp
        ring
      rw [he, Real.exp_add, Real.exp_neg, Real.exp_log (hz k)]
    have hb := largest_tail_bound htail arr (k + 1) (d (k + 1)) (B * Real.log (z k))
      (Nat.succ_pos _) (hd _ (Nat.succ_pos _)) hk
    have hthreshold : B * largestScale (k + 1) (d (k + 1)) =
        (B * Real.log (z k)) * ((d (k + 1)) ^ 2)⁻¹ := by
      unfold largestScale
      change B * (_ * Real.log (z k)) = _
      ring
    rw [hthreshold]
    refine hb.trans ?_
    change C * z k * Real.exp _ / _ ≤ C * (z k)⁻¹
    rw [hExp, show C * z k * ((z k)⁻¹ * (z k)⁻¹) = C * (z k)⁻¹ by
      field_simp]
    exact div_le_self (mul_nonneg hC.le (inv_nonneg.mpr (hz k).le)) hk
  have hconv := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hsmall
  rw [sub_zero] at hconv
  unfold WithHighProbability
  apply hconv.congr
  intro k
  have hcompl := measureReal_compl (μ := permLaw (k + 1) arr (d (k + 1)))
    (s := {σ | B * largestScale (k + 1) (d (k + 1)) < (largestCycle σ : ℝ)})
    MeasurableSet.of_discrete
  simpa [chance, Set.compl_setOf, not_lt, pathLaws] using hcompl.symm

end LuceCycles.Tier1
