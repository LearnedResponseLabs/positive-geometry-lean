-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.CycleMass
import LuceCycles.Tier3.DustRate

open Filter MeasureTheory Equiv Equiv.Perm
open scoped BigOperators BoundedContinuousFunction Topology

namespace LuceCycles.Tier3

theorem normalized_nonneg {n : ℕ} (σ : Perm (Fin n)) (j : ℕ) :
    0 ≤ normalizedCycles σ j := by unfold normalizedCycles; positivity

theorem normalized_summable {n : ℕ} (σ : Perm (Fin n)) : Summable (normalizedCycles σ) := by
  apply summable_of_ne_finset_zero (s := Finset.range (cycleLengths σ).card)
  intro j hj
  unfold normalizedCycles
  rw [rankedLength_zero_of_long σ (by simpa using hj)]
  simp

def prefixMass (K : ℕ) (x : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range K, x j

noncomputable def remainingMass (K : ℕ) (x : ℕ → ℝ) : ℝ := ∑' j, x (j + K)

theorem prefix_remaining (K : ℕ) {x : ℕ → ℝ} (hx : Summable x) :
    prefixMass K x + remainingMass K x = ∑' j, x j :=
  hx.sum_add_tsum_nat_add K

theorem remainingMass_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (K : ℕ) :
    0 ≤ remainingMass K x := tsum_nonneg fun j => hx (j + K)

theorem remainingMass_le_short {n : ℕ} (hn : 0 < n)
    (σ : Perm (Fin n)) {K : ℕ} (hK : 0 < K) :
    remainingMass K (normalizedCycles σ) ≤ shortCycleMass ((K : ℝ)⁻¹) σ := by
  classical
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let x := normalizedCycles σ
  have hx : Summable x := normalized_summable σ
  have h₁ : x K ≤ (K : ℝ)⁻¹ := by
    by_contra! hh
    have hlt : (∑ _j ∈ Finset.range K, (K : ℝ)⁻¹) < prefixMass K x := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne')
      intro j hj
      have h : x K ≤ x j := div_le_div_of_nonneg_right
        (by exact_mod_cast rankedLength_antitone σ (Finset.mem_range.mp hj).le) hnR.le
      exact hh.trans_le h
    have hsum : (∑ _j ∈ Finset.range K, (K : ℝ)⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_inv_cancel₀ hKr.ne'
    rw [hsum] at hlt
    have hRest := remainingMass_nonneg (normalized_nonneg σ) K
    have he := prefix_remaining K hx
    rw [normalized_sum hn σ] at he
    linarith
  let f (j : ℕ) := if (rankedLength σ j : ℝ) ≤ (K : ℝ)⁻¹ * n then x j else 0
  have hfx : Summable f := hx.of_nonneg_of_le
    (by intro j; dsimp [f]; split_ifs <;> first | exact normalized_nonneg σ j | exact le_rfl)
    (by intro j; dsimp [f]; split_ifs <;> first | exact normalized_nonneg σ j | exact le_rfl)
  have hTerm (j : ℕ) : x (j + K) ≤ f (j + K) := by
    have h : x (j + K) ≤ (K : ℝ)⁻¹ := le_trans
      (div_le_div_of_nonneg_right
        (by exact_mod_cast rankedLength_antitone σ (by omega : K ≤ j + K)) hnR.le) h₁
    exact le_of_eq (if_pos ((div_le_iff₀ hnR).mp h)).symm
  rw [shortCycleMass_eq_ranks]
  change (∑' j, x (j + K)) ≤ ∑' j, f j
  exact Summable.tsum_le_tsum_of_inj (fun j => j + K)
    (fun i j h => Nat.add_right_cancel h)
    (fun j _ => by dsimp [f]; split_ifs <;> first | exact normalized_nonneg σ j | exact le_rfl)
    hTerm ((summable_nat_add_iff K).mpr hx) hfx

/-- The continuous prefix test, clipped to the unit interval. -/
noncomputable def remainingMassTest (K : ℕ) : (ℕ → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (max 0 (1 - prefixMass K x)))
    (by unfold prefixMass; fun_prop)
    1 (by intro x; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact min_le_left _ _)

theorem remainingMassTest_bounds (K : ℕ) (x : ℕ → ℝ) :
    0 ≤ remainingMassTest K x ∧ remainingMassTest K x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem remainingMassTest_eq {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (K : ℕ) :
    remainingMassTest K (normalizedCycles σ) = remainingMass K (normalizedCycles σ) := by
  have he := prefix_remaining K (normalized_summable σ)
  rw [normalized_sum hn σ] at he
  have h₁ := remainingMass_nonneg (normalized_nonneg σ) K
  have h₂ : 0 ≤ prefixMass K (normalizedCycles σ) :=
    Finset.sum_nonneg fun j _ => normalized_nonneg σ j
  change min 1 (max 0 (1 - prefixMass K (normalizedCycles σ))) = _
  rw [show 1 - prefixMass K (normalizedCycles σ) = remainingMass K (normalizedCycles σ) by linarith,
    max_eq_right h₁, min_eq_right (by linarith)]

theorem dust_limsup_limit (arr : Arrangement) (d : ℕ → ℝ)
    {C : ℝ} {n₀ : ℕ}
    (_hC : 0 < C)
    (hRate : ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ C * ε ^ dustExponent) :
    Tendsto (fun ε : ℝ => limsup (fun k => ∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  let f (ε : ℝ) (k : ℕ) := ∫ σ, shortCycleMass ε σ ∂pathLaws arr d k
  have hLower (ε : ℝ) (k : ℕ) : 0 ≤ f ε k :=
    integral_nonneg fun σ => shortCycleMass_nonneg σ ε
  have hUpper (ε : ℝ) (k : ℕ) : f ε k ≤ 1 := by
    dsimp [f, pathLaws]
    simpa using integral_mono (μ := permLaw (k + 1) arr (d (k + 1)))
      Integrable.of_finite Integrable.of_finite (fun σ => shortCycleMass_le_one (Nat.succ_pos k) σ ε)
  have hLow (ε : ℝ) : IsBoundedUnder (· ≥ ·) atTop (f ε) :=
    ⟨0, eventually_map.2 (Eventually.of_forall (hLower ε))⟩
  have hHigh (ε : ℝ) : IsBoundedUnder (· ≤ ·) atTop (f ε) :=
    ⟨1, eventually_map.2 (Eventually.of_forall (hUpper ε))⟩
  have hPow : Tendsto (fun ε : ℝ => C * ε ^ dustExponent) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 dustExponent
      (Or.inr dustExponent_pos.le)).tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [Real.zero_rpow dustExponent_pos.ne', mul_zero] using h.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPow ?_ ?_
  · exact Eventually.of_forall fun ε => le_limsup_of_frequently_le
      (Frequently.of_forall (hLower ε)) (hHigh ε)
  · have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
      have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
      have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
      exact h₁.and h₂
    filter_upwards [hI] with ε hε
    apply limsup_le_of_le (hLow ε).isCoboundedUnder_le
    filter_upwards [eventually_ge_atTop n₀] with k hk
    exact hRate k ε (by omega) hε.1 hε.2

theorem limit_has_unit_mass (arr : Arrangement) (d : ℕ → ℝ)
    {C : ℝ} {n₀ : ℕ}
    (hRate : ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ C * ε ^ dustExponent)
    (φ : ℕ → ℕ) (Λ : Measure (ℕ → ℝ)) (hφ : StrictMono φ)
    (hΛ : IsProbabilityMeasure Λ) (hSupp : ∀ᵐ x ∂Λ, x ∈ rankedSubprobabilitySimplex)
    (hWeak : WeakLimit (rankedCycleLaws arr d ∘ φ) Λ) :
    ∀ᵐ x ∂Λ, ∑' j, x j = 1 := by
  letI := hΛ
  let G (x : ℕ → ℝ) := ⨅ K : ℕ, remainingMassTest K x
  have hGm : Measurable G := Measurable.iInf fun K => (remainingMassTest K).continuous.measurable
  have hGB (x : ℕ → ℝ) : BddBelow (Set.range fun K => remainingMassTest K x) :=
    ⟨0, by rintro _ ⟨K, rfl⟩; exact (remainingMassTest_bounds K x).1⟩
  have hG0 (x : ℕ → ℝ) : 0 ≤ G x := le_ciInf fun K => (remainingMassTest_bounds K x).1
  have hGle (K : ℕ) (x : ℕ → ℝ) : G x ≤ remainingMassTest K x := ciInf_le (hGB x) K
  have hGi : Integrable G Λ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hGm.aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
      exact (hGle 0 x).trans (remainingMassTest_bounds 0 x).2)
  have hEstimate (K : ℕ) (hK : 0 < K) :
      (∫ x, G x ∂Λ) ≤ C * ((K : ℝ)⁻¹) ^ dustExponent := by
    have hBounded := (remainingMassTest K).integrable Λ
    refine (integral_mono hGi hBounded (hGle K)).trans ?_
    have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
    have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    apply le_of_tendsto (hWeak (remainingMassTest K))
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n₀)] with k hk
    change (∫ x, remainingMassTest K x ∂(rankedCycleLaws arr d (φ k))) ≤ _
    rw [rankedCycleLaws, integral_map Measurable.of_discrete.aemeasurable
      (remainingMassTest K).continuous.measurable.aestronglyMeasurable]
    have hn := Nat.succ_pos (φ k)
    simp_rw [remainingMassTest_eq hn]
    exact (integral_mono Integrable.of_finite Integrable.of_finite
      (fun σ => remainingMass_le_short hn σ hK)).trans
      (hRate (φ k) _ (by omega) (inv_pos.mpr hK₀) (inv_le_one_of_one_le₀ hK₁))
  have h₀ : (∫ x, G x ∂Λ) ≤ 0 := by
    have hLim : Tendsto (fun K : ℕ => C * ((K : ℝ)⁻¹) ^ dustExponent) atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 dustExponent
        (Or.inr dustExponent_pos.le)).tendsto.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
      simpa only [Function.comp_apply, Pi.inv_apply, Real.zero_rpow dustExponent_pos.ne', mul_zero]
        using h.const_mul C
    apply ge_of_tendsto hLim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    exact hEstimate K (zero_lt_one.trans_le hK)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hG0) hGi).1
    (le_antisymm h₀ (integral_nonneg hG0))
  filter_upwards [hzero, hSupp] with x hz hx
  have hLo : 1 - ∑' j, x j ≤ G x := by
    apply le_ciInf
    intro K
    have h := hx.2.2.1.sum_le_tsum (Finset.range K) (fun j _ => hx.2.1 j)
    change 1 - ∑' j, x j ≤ min 1 (max 0 (1 - prefixMass K x))
    apply le_min
    · have hh : 0 ≤ ∑' j, x j := tsum_nonneg hx.2.1
      linarith
    · exact (sub_le_sub_left h 1).trans (le_max_right _ _)
  have hz' : G x = 0 := hz
  linarith [hx.2.2.2]

end LuceCycles.Tier3
