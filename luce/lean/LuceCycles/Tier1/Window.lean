-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier1.PDFacts
import LuceCycles.Statements.Section02

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LuceCycles.Tier1

private theorem largest_mean_lower {a A : ℝ} (hs : scaleBounds a A)
    (arr : Arrangement) (n : ℕ) (d : ℝ) (hn : 0 < n) (hd : slopeRange d) :
    a * min (((n : ℝ) * d ^ 2)⁻¹) 1 ≤
      ∫ σ, (largestCycle σ : ℝ) / n ∂permLaw n arr d := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let s : Fin n := ⟨0, hn⟩
  have h := (hs.2.2 arr n d s hn hd).1
  calc
    _ = (a * min ((d ^ 2)⁻¹) n) / n := by
      rw [mul_div_assoc, ← min_div_div_right hnR.le, div_self hnR.ne']
      rw [mul_inv_rev, div_eq_mul_inv, mul_comm ((d ^ 2)⁻¹)]
    _ ≤ expectedCycle arr d s / n := div_le_div_of_nonneg_right h hnR.le
    _ = ∫ σ, (cycleLength σ s : ℝ) / n ∂permLaw n arr d := by
      rw [integral_div]
      rfl
    _ ≤ _ := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro σ
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cycleLength_le_largest σ s)) hnR.le

private theorem largest_mean_event_upper {n : ℕ} (arr : Arrangement) (d ε : ℝ)
    (hn : 0 < n) (hε : 0 < ε) :
    (∫ σ, (largestCycle σ : ℝ) / n ∂permLaw n arr d) ≤
      ε + chance (permLaw n arr d) {σ | ε * n ≤ (largestCycle σ : ℝ)} := by
  let E : Set (Equiv.Perm (Fin n)) := {σ | ε * n ≤ (largestCycle σ : ℝ)}
  let X (σ : Equiv.Perm (Fin n)) := (largestCycle σ : ℝ) / n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∫ σ, ε + E.indicator (fun _ => (1 : ℝ)) σ ∂permLaw n arr d := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro σ
      change X σ ≤ ε + E.indicator (fun _ => 1) σ
      by_cases hσ : σ ∈ E
      · rw [Set.indicator_of_mem hσ]
        exact (normalized_largest_mem σ).2.trans (by linarith)
      · rw [Set.indicator_of_notMem hσ, add_zero]
        apply (div_le_iff₀ hnR).2
        exact (not_le.mp hσ).le
    _ = _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_event MeasurableSet.of_discrete]
      simp [E]

private theorem largest_sq_mean_upper {a A : ℝ} (hs : scaleBounds a A)
    (arr : Arrangement) (n : ℕ) (d : ℝ) (hn : 0 < n) (hd : slopeRange d) :
    (∫ σ, ((largestCycle σ : ℝ) / n) ^ 2 ∂permLaw n arr d) ≤ A / ((n : ℝ) * d ^ 2) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hA := hs.1.le.trans hs.2.1
  calc
    _ ≤ ∫ σ, (∑ s : Fin n, (cycleLength σ s : ℝ)) / (n : ℝ) ^ 2 ∂permLaw n arr d := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro σ
      change ((largestCycle σ : ℝ) / n) ^ 2 ≤ (∑ s : Fin n, (cycleLength σ s : ℝ)) / (n : ℝ) ^ 2
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast largest_le_sum_lengths σ) (sq_nonneg _)
    _ = (∑ s : Fin n, expectedCycle arr d s) / (n : ℝ) ^ 2 := by
      rw [integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      rfl
    _ ≤ (∑ _s : Fin n, A * (d ^ 2)⁻¹) / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact Finset.sum_le_sum fun s _ => (hs.2.2 arr n d s hn hd).2.trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd0 := hd.1.ne'
      field_simp

theorem window_from_scale : Statements.thm_scale → Statements.cor_window := by
  rintro ⟨a, A, hs⟩
  have ha := hs.1
  have hA : 0 < A := ha.trans_le hs.2.1
  constructor
  · intro κ hκ
    let l : ℝ := a * min ((2 * κ ^ 2)⁻¹) 1
    have hl : 0 < l := mul_pos ha (lt_min (by positivity) zero_lt_one)
    have hε : 0 < l / 2 := by positivity
    refine ⟨l / 2, hε, fun d arr hd hlim => ?_⟩
    have hlarge : κ ^ 2 < 2 * κ ^ 2 := by nlinarith [sq_pos_of_pos hκ]
    filter_upwards [hlim.eventually_lt_const hlarge] with k hk
    have hn : 0 < k + 1 := Nat.succ_pos _
    have hdk := hd _ hn
    have hz : 0 < ((k + 1 : ℕ) : ℝ) * d (k + 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos hdk.1)
    have hz' : ((k + 1 : ℕ) : ℝ) * d (k + 1) ^ 2 ≤ 2 * κ ^ 2 := hk.le
    have hlo : l ≤ a * min ((((k + 1 : ℕ) : ℝ) * d (k + 1) ^ 2)⁻¹) 1 :=
      mul_le_mul_of_nonneg_left (min_le_min (inv_le_inv₀ (by positivity) (by positivity) |>.mpr hz') le_rfl)
        ha.le
    have hp := (hlo.trans (largest_mean_lower hs arr (k + 1) (d (k + 1)) hn hdk)).trans
      (largest_mean_event_upper arr (d (k + 1)) (l / 2) hn hε)
    have hp' : l / 2 ≤ chance (permLaw (k + 1) arr (d (k + 1)))
        {σ | l / 2 * ((k + 1 : ℕ) : ℝ) ≤ (largestCycle σ : ℝ)} := by linarith
    simpa only [pathLaws, Nat.cast_add, Nat.cast_one] using hp'
  · refine ⟨2 * Real.sqrt A, fun κ d arr hκ hκ₀ hd hlim ϕ hϕ hw => ?_⟩
    have hsq : 4 * A < κ ^ 2 := by
      have h1 := pow_lt_pow_left₀ hκ₀ (by positivity) (n := 2) (by norm_num)
      nlinarith [Real.sq_sqrt hA.le]
    have hevent : ∀ᶠ k in atTop, (∫ x, firstSquare x ∂rankedCycleLaws arr d k) ≤ 1 / 4 := by
      filter_upwards [hlim.eventually_const_lt hsq] with k hk
      rw [ranked_firstSquare_integral]
      have hn : 0 < k + 1 := Nat.succ_pos _
      have hdk := hd _ hn
      refine (largest_sq_mean_upper hs arr (k + 1) (d (k + 1)) hn hdk).trans ?_
      change 4 * A < ((k + 1 : ℕ) : ℝ) * (d (k + 1)) ^ 2 at hk
      apply (div_le_iff₀ (mul_pos (by positivity) (sq_pos_of_pos hdk.1))).2
      linarith
    have hle : (∫ x, firstSquare x ∂poissonDirichlet) ≤ 1 / 4 :=
      le_of_tendsto (hw firstSquare) (hϕ.tendsto_atTop.eventually hevent)
    linarith [pd_firstSquare_mean]

end LuceCycles.Tier1
