/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualVolume

noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace Laminar

lemma dual_isClosed_cornerSimplex (k : ℕ) : IsClosed (cornerSimplex k) := by
  unfold cornerSimplex
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma dual_corner_cons (k : ℕ) (t : ℝ) (w : Fin k → ℝ) :
    Fin.cons t w ∈ cornerSimplex (k + 1) ↔
      0 ≤ t ∧ (∀ i, 0 ≤ w i) ∧ t + ∑ i, w i ≤ 1 := by
  simp [cornerSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ, and_assoc]

lemma dual_corner_slice (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    {w : Fin k → ℝ | Fin.cons t w ∈ cornerSimplex (k + 1)} =
      (1 - t) • cornerSimplex k := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  ext w
  rw [Set.mem_setOf_eq, dual_corner_cons, Set.mem_smul_set]
  constructor
  · rintro ⟨_, hw, hsum⟩
    refine ⟨fun i => w i / (1 - t), ⟨fun i => div_nonneg (hw i) hpos.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, div_le_iff₀ hpos]
      linarith
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
  · rintro ⟨v, ⟨hv, hsum⟩, rfl⟩
    refine ⟨ht, fun i => mul_nonneg hpos.le (hv i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    nlinarith

lemma dual_integral_power (k : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, (1 - t) ^ k / (k.factorial : ℝ)) =
      1 / ((k + 1).factorial : ℝ) := by
  rw [integral_div, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ k) 1]
  simp only [sub_self, sub_zero]
  rw [integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- The corner simplex has volume `1 / k!`. -/
theorem volume_cornerSimplex (k : ℕ) : volume (cornerSimplex k) = ENNReal.ofReal (1 / k.factorial) := by
  induction k with
  | zero =>
    have he : cornerSimplex 0 = Set.univ := by ext w; simp [cornerSimplex]
    rw [he, volume_pi, Measure.pi_univ]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
    rw [← hp.measure_preimage (dual_isClosed_cornerSimplex (k+1)).measurableSet.nullMeasurableSet]
    change (volume.prod volume) (e.symm ⁻¹' cornerSimplex (k+1)) = _
    rw [Measure.prod_apply (e.symm.measurable (dual_isClosed_cornerSimplex (k+1)).measurableSet)]
    have he : (fun t : ℝ => volume (Prod.mk t ⁻¹' (e.symm ⁻¹' cornerSimplex (k+1)))) =ᵐ[volume]
        (Icc (0:ℝ) 1).indicator (fun t => ENNReal.ofReal ((1-t)^k / (k.factorial:ℝ))) := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hne] with t htne
      have hs : Prod.mk t ⁻¹' (e.symm ⁻¹' cornerSimplex (k+1)) =
          {w : Fin k → ℝ | Fin.cons t w ∈ cornerSimplex (k+1)} := by
        ext w
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]
      rw [hs]
      by_cases ht : t ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem ht, dual_corner_slice k ht.1 (lt_of_le_of_ne ht.2 htne),
          Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ht.2), ih]
        simp only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one]
        rw [← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ht.2) k)]
        congr 1
        ring
      · rw [indicator_of_notMem ht]
        have hempty : {w : Fin k → ℝ | Fin.cons t w ∈ cornerSimplex (k+1)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          change Fin.cons t w ∈ cornerSimplex (k+1) at hw
          rw [dual_corner_cons] at hw
          apply ht
          exact ⟨hw.1, le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw.2.1 i)) hw.2.2⟩
        rw [hempty, measure_empty]
    rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun t : ℝ => (1-t)^k / (k.factorial:ℝ)) (Icc 0 1) :=
      (((continuous_const.sub continuous_id).pow k).div_const _).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint, dual_integral_power]
    exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun t ht => by
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k) (by positivity))

end Laminar
