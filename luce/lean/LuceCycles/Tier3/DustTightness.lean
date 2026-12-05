-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier3.DustLimits

open Filter MeasureTheory Equiv Equiv.Perm
open scoped BigOperators ENNReal Topology

namespace LuceCycles.Tier3

private theorem cycleLengths_card_le {n : ℕ} (σ : Perm (Fin n)) :
    (cycleLengths σ).card ≤ n := by
  have hc (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have ht := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      rw [Multiset.card_cons, Multiset.sum_cons]
      omega
  have h := hc σ.partition.parts (fun i hi => σ.partition.parts_pos hi)
  change σ.partition.parts.card ≤ n
  exact h.trans_eq (σ.partition.parts_sum.trans (Fintype.card_fin n))

private theorem uniform_remaining_mean (arr : Arrangement) (d : ℕ → ℝ)
    {C : ℝ} {n₀ : ℕ}
    (hRate : ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ C * ε ^ dustExponent)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k, (∫ σ, remainingMass K (normalizedCycles σ) ∂pathLaws arr d k) ≤ δ := by
  have hLim : Tendsto (fun K : ℕ => C * ((K : ℝ)⁻¹) ^ dustExponent) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 dustExponent
      (Or.inr dustExponent_pos.le)).tendsto.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa only [Function.comp_apply, Pi.inv_apply, Real.zero_rpow dustExponent_pos.ne', mul_zero]
      using h.const_mul C
  have hSize : ∀ᶠ K : ℕ in atTop, C * ((K : ℝ)⁻¹) ^ dustExponent < δ :=
    hLim.eventually_lt_const hδ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hSize
  let K := max 1 (max K₀ n₀)
  have hKK : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKn : n₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hKr : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨K, fun k => ?_⟩
  letI : IsProbabilityMeasure (pathLaws arr d k) := inferInstanceAs
    (IsProbabilityMeasure (permLaw (k + 1) arr (d (k + 1))))
  by_cases hk : n₀ ≤ k + 1
  · have hMean := hRate k _ hk (inv_pos.mpr (by linarith : 0 < (K : ℝ)))
      (inv_le_one_of_one_le₀ hKr)
    calc
      _ ≤ ∫ σ, shortCycleMass ((K : ℝ)⁻¹) σ ∂pathLaws arr d k :=
        integral_mono Integrable.of_finite Integrable.of_finite
          (fun σ => remainingMass_le_short (Nat.succ_pos k) σ hK)
      _ ≤ _ := hMean.trans (hK₀ K hKK).le
  · have hZero (σ : Perm (Fin (k + 1))) : remainingMass K (normalizedCycles σ) = 0 := by
      have hz (j : ℕ) : normalizedCycles σ (j + K) = 0 := by
        rw [normalizedCycles, rankedLength_zero_of_long σ
          ((cycleLengths_card_le σ).trans (by omega))]
        simp
      simp only [remainingMass, hz, tsum_zero]
    simp only [hZero, integral_zero]
    exact hδ.le

private def prefixEnvelope (K : ℕ → ℕ) (ε : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {x | (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ M, prefixMass M x ≤ 1) ∧
    ∀ j M, (∑ i ∈ Finset.range M, x (i + K j)) ≤ ε j}

private theorem envelope_compact (K : ℕ → ℕ) (ε : ℕ → ℝ) :
    IsCompact (prefixEnvelope K ε) := by
  have hBox : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hBox.of_isClosed_subset ?_ (fun x hx _ _ => hx.1 _)
  have h₁ : IsClosed (⋂ j : ℕ, {x : ℕ → ℝ | x j ∈ Set.Icc 0 1}) :=
    isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply j)
  have h₂ : IsClosed (⋂ M : ℕ, {x : ℕ → ℝ | prefixMass M x ≤ 1}) := by
    apply isClosed_iInter
    intro M
    exact isClosed_le (by unfold prefixMass; fun_prop) continuous_const
  have h₃ : IsClosed (⋂ j : ℕ, ⋂ M : ℕ, {x : ℕ → ℝ |
      (∑ i ∈ Finset.range M, x (i + K j)) ≤ ε j}) := by
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro M
    exact isClosed_le (by fun_prop) continuous_const
  convert h₁.inter (h₂.inter h₃) using 1
  ext x
  simp [prefixEnvelope]

private theorem envelope_summable {K : ℕ → ℕ} {ε : ℕ → ℝ}
    (x : prefixEnvelope K ε) : Summable x.val :=
  summable_of_sum_range_le (fun j => (x.property.1 j).1) x.property.2.1

private theorem envelope_tail {K : ℕ → ℕ} {ε : ℕ → ℝ}
    (x : prefixEnvelope K ε) (j : ℕ) : remainingMass (K j) x.val ≤ ε j :=
  ((summable_nat_add_iff (K j)).mpr (envelope_summable x)).tsum_le_of_sum_range_le
    (x.property.2.2 j)

private noncomputable def envelopeToLp {K : ℕ → ℕ} {ε : ℕ → ℝ}
    (x : prefixEnvelope K ε) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨x.val, memℓp_gen (by
    have h (j : ℕ) : ‖x.val j‖ ^ (1 : ℝ≥0∞).toReal = x.val j := by
      simp [Real.norm_eq_abs, abs_of_nonneg (x.property.1 j).1]
    simpa only [h] using envelope_summable x)⟩

private theorem lp_one_dist (x y : lp (fun _ : ℕ => ℝ) 1) :
    dist x y = ∑' j, |x j - y j| := by
  simp only [dist_eq_norm, lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
    ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs, lp.coeFn_sub,
    Pi.sub_apply]

private theorem envelope_continuous {K : ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Continuous (envelopeToLp : prefixEnvelope K ε → lp (fun _ : ℕ => ℝ) 1) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.2
  intro η hη
  obtain ⟨j, hj⟩ := (hε.eventually_lt_const (show 0 < η / 4 by positivity)).exists
  let f (y : prefixEnvelope K ε) := ∑ i ∈ Finset.range (K j), |y.val i - x.val i|
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).abs
  have h0 : f x = 0 := by simp [f]
  have hLim : Tendsto f (𝓝 x) (𝓝 0) := h0 ▸ hf.continuousAt
  filter_upwards [hLim.eventually_lt_const (show 0 < η / 2 by positivity)] with y hy
  rw [lp_one_dist]
  change (∑' i, |y.val i - x.val i|) < η
  have hsum : Summable (fun i => |y.val i - x.val i|) :=
    ((envelope_summable y).sub (envelope_summable x)).abs
  rw [← hsum.sum_add_tsum_nat_add (K j)]
  have htail : (∑' i, |y.val (i + K j) - x.val (i + K j)|) ≤ ε j + ε j := by
    have hys := (summable_nat_add_iff (K j)).mpr (envelope_summable y)
    have hxs := (summable_nat_add_iff (K j)).mpr (envelope_summable x)
    calc
      _ ≤ ∑' i, (y.val (i + K j) + x.val (i + K j)) := by
        apply ((summable_nat_add_iff (K j)).mpr hsum).tsum_le_tsum _ (hys.add hxs)
        intro i
        have hy := (y.property.1 (i + K j)).1
        have hx := (x.property.1 (i + K j)).1
        rw [abs_le]
        constructor <;> linarith
      _ = remainingMass (K j) y.val + remainingMass (K j) x.val := hys.tsum_add hxs
      _ ≤ _ := add_le_add (envelope_tail y j) (envelope_tail x j)
  change f y + _ < η
  linarith

/-- Uniform tail means give compact containment in the norm topology of ℓ¹. -/
theorem tight_cycles_of_mean (arr : Arrangement) (d : ℕ → ℝ)
    {C : ℝ} {n₀ : ℕ}
    (hRate : ∀ (k : ℕ) (ε : ℝ), n₀ ≤ k + 1 → 0 < ε → ε ≤ 1 →
      (∫ σ, shortCycleMass ε σ ∂pathLaws arr d k) ≤ C * ε ^ dustExponent) :
    TightNormalizedCycles (pathLaws arr d) := by
  intro η hη
  let ε (j : ℕ) : ℝ := 1 / 2 / 2 ^ j
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j k,
      (∫ σ, remainingMass (K j) (normalizedCycles σ) ∂pathLaws arr d k) ≤ η * (ε j) ^ 2 := by
    choose K h using fun j : ℕ =>
      uniform_remaining_mean arr d hRate (η * (ε j) ^ 2) (by positivity)
    exact ⟨K, h⟩
  have hεs : Summable ε := summable_geometric_two' 1
  have hεsum : ∑' j, ε j = 1 := tsum_geometric_two' 1
  have hεlim : Tendsto ε atTop (𝓝 0) := hεs.tendsto_atTop_zero
  let E := prefixEnvelope K ε
  let T : Set (lp (fun _ : ℕ => ℝ) 1) := Set.range (envelopeToLp : E → _)
  have hT : IsCompact T := by
    letI : CompactSpace E := isCompact_iff_compactSpace.mp (envelope_compact K ε)
    exact isCompact_range (envelope_continuous hεlim)
  refine ⟨T, hT, fun k => ?_⟩
  let μ := pathLaws arr d k
  letI : IsProbabilityMeasure μ := by dsimp [μ, pathLaws]; infer_instance
  let G : Set (Perm (Fin (k + 1))) :=
    {σ | normalizedCycles σ ∈ ((↑) '' T : Set (ℕ → ℝ))}
  let Bad (j : ℕ) : Set (Perm (Fin (k + 1))) :=
    {σ | ε j < remainingMass (K j) (normalizedCycles σ)}
  have hBad : Gᶜ ⊆ ⋃ j, Bad j := by
    intro σ hσ
    by_contra! hf
    apply hσ
    have hs := normalized_summable σ
    have htot := normalized_sum (Nat.succ_pos k) σ
    have hEnv : normalizedCycles σ ∈ E := by
      refine ⟨fun j => ⟨normalized_nonneg σ j, ?_⟩, fun M => ?_, fun j M => ?_⟩
      · rw [← htot]
        exact hs.le_tsum j (fun i _ => normalized_nonneg σ i)
      · rw [← htot]
        exact hs.sum_le_tsum _ (fun i _ => normalized_nonneg σ i)
      · have h := ((summable_nat_add_iff (K j)).mpr hs).sum_le_tsum (Finset.range M)
          (fun i _ => normalized_nonneg σ (i + K j))
        exact h.trans (le_of_not_gt (fun h => hf (Set.mem_iUnion.2 ⟨j, h⟩)))
    exact ⟨envelopeToLp ⟨normalizedCycles σ, hEnv⟩, ⟨⟨normalizedCycles σ, hEnv⟩, rfl⟩, rfl⟩
  have hCh (j : ℕ) : chance μ (Bad j) ≤ η * ε j := by
    calc
      _ ≤ (∫ σ, remainingMass (K j) (normalizedCycles σ) ∂μ) / ε j := by
        apply Tier1.chance_le_integral_div (hε j) Integrable.of_finite
          (fun σ => remainingMass_nonneg (normalized_nonneg σ) (K j))
        intro σ hσ
        exact (show ε j < remainingMass (K j) (normalizedCycles σ) from hσ).le
      _ ≤ (η * (ε j) ^ 2) / ε j := div_le_div_of_nonneg_right (hK j k) (hε j).le
      _ = _ := by field_simp
  have hBound : μ Gᶜ ≤ ENNReal.ofReal η := by
    calc
      _ ≤ μ (⋃ j, Bad j) := measure_mono hBad
      _ ≤ ∑' j, μ (Bad j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (η * ε j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        have h := ENNReal.ofReal_le_ofReal (hCh j)
        rw [chance, ofReal_measureReal (measure_ne_top μ (Bad j))] at h
        exact h
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hεs.mul_left η),
          tsum_mul_left, hεsum, mul_one]
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal hη.le, ← measureReal_def, measureReal_compl MeasurableSet.of_discrete] at hB
  simp [measureReal_def] at hB
  change 1 - η ≤ μ.real G
  change 1 ≤ η + μ.real G at hB
  linarith

theorem nodust_from_bound : Statements.lem_nodust_bound → Statements.thm_nodust := by
  intro hBound d κ hwin arr
  obtain ⟨C, n₀, hC, hRate⟩ := dust_mean_power hBound d κ hwin arr
  refine ⟨dust_limsup_limit arr d hC hRate, ⟨C, n₀, ?_⟩,
    limit_has_unit_mass arr d hRate, tight_cycles_of_mean arr d hRate⟩
  intro k ε hk hε hε₁
  have h := hRate k ε hk hε hε₁
  refine ⟨h, ?_⟩
  change chance (permLaw (k + 1) arr (d (k + 1)))
    {σ | (largestCycle σ : ℝ) ≤ ε * ((k : ℝ) + 1)} ≤ C * ε ^ dustExponent
  simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
    (largest_le_chance_shortMean (Nat.succ_pos k) arr (d (k + 1)) ε).trans h

end LuceCycles.Tier3
