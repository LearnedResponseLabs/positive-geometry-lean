-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section03
import LuceCycles.Tier1.CycleFacts
import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.Tier1

private def boolValue (b : Bool) : ℝ := if b then 1 else 0

private instance {m : ℕ} {p : Fin m → Set.Icc (0 : ℝ) 1} :
    IsProbabilityMeasure (indicatorLaw p) := by
  unfold indicatorLaw
  infer_instance

private theorem boolValue_mean (p : Set.Icc (0 : ℝ) 1) :
    (∫ b, boolValue b ∂bernoulliMeasure true false p) = (p : ℝ) := by
  rw [integral_bernoulliMeasure]
  simp [boolValue]

private theorem boolValue_variance (p : Set.Icc (0 : ℝ) 1) :
    variance boolValue (bernoulliMeasure true false p) = (p : ℝ) * (1 - p) := by
  rw [variance_eq_integral (Measurable.of_discrete : Measurable boolValue).aemeasurable, boolValue_mean,
    integral_bernoulliMeasure]
  simp only [boolValue, ↓reduceIte, Bool.false_eq_true, zero_sub, smul_eq_mul]
  ring

private theorem indicatorSum_mean {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) :
    (∫ b, indicatorSum b ∂indicatorLaw p) = ∑ i, (p i : ℝ) := by
  change (∫ b : Fin m → Bool, ∑ i, boolValue (b i) ∂indicatorLaw p) = _
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ b : Fin m → Bool, boolValue (b i) ∂Measure.pi
    (fun j => bernoulliMeasure true false (p j))) = _
  have heval : Measurable (fun b : Fin m → Bool => b i) := measurable_pi_apply i
  rw [← integral_map (f := boolValue) heval.aemeasurable
    (Measurable.of_discrete : Measurable boolValue).aestronglyMeasurable,
    (measurePreserving_eval (fun j => bernoulliMeasure true false (p j)) i).map_eq]
  exact boolValue_mean _

private theorem indicatorSum_variance {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) :
    variance indicatorSum (indicatorLaw p) = ∑ i, (p i : ℝ) * (1 - p i) := by
  have hlp (i : Fin m) : MemLp boolValue 2 (bernoulliMeasure true false (p i)) := by
    apply MemLp.of_bound (Measurable.of_discrete : Measurable boolValue).aestronglyMeasurable 1
    exact ae_of_all _ fun b => by cases b <;> simp [boolValue]
  have hfun : indicatorSum = (∑ i : Fin m, fun b : Fin m → Bool => boolValue (b i)) := by
    funext b
    simp only [Finset.sum_apply, indicatorSum, boolValue]
  rw [hfun, indicatorLaw, variance_sum_pi hlp]
  exact Finset.sum_congr rfl fun i _ => boolValue_variance (p i)

private theorem exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := x) (by simpa [Real.norm_eq_abs] using hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  linarith [le_abs_self (Real.exp x - 1 - x)]

private theorem single_centered_mgf (p : Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : |t| ≤ 1) :
    (∫ b, Real.exp (t * (boolValue b - p)) ∂bernoulliMeasure true false p) ≤
      Real.exp (t ^ 2 * ((p : ℝ) * (1 - p))) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hp' : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpos : |t * (1 - (p : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hp']
    exact (mul_le_mul_of_nonneg_right ht hp').trans (by linarith)
  have hneg : |t * (0 - (p : ℝ))| ≤ 1 := by
    rw [zero_sub, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right ht hp).trans (by simpa using p.2.2)
  rw [integral_bernoulliMeasure]
  simp only [boolValue, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (exp_le_quadratic hpos) hp)
    (mul_le_mul_of_nonneg_left (exp_le_quadratic hneg) hp')).trans ?_
  exact (show _ = t ^ 2 * ((p : ℝ) * (1 - p)) + 1 by ring).le.trans
    (Real.add_one_le_exp _)

private theorem centered_indicator_mgf {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    mgf (fun b => indicatorSum b - ∫ b, indicatorSum b ∂indicatorLaw p) (indicatorLaw p) t ≤
      Real.exp (t ^ 2 * variance indicatorSum (indicatorLaw p)) := by
  rw [indicatorSum_mean, indicatorSum_variance, mgf]
  have hsum (b : Fin m → Bool) :
      t * (indicatorSum b - ∑ i, (p i : ℝ)) =
        ∑ i, t * (boolValue (b i) - p i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, indicatorSum, boolValue]
  simp_rw [hsum, Real.exp_sum]
  unfold indicatorLaw
  rw [integral_fintype_prod_eq_prod (fun i b => Real.exp (t * (boolValue b - p i)))]
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    exact integral_nonneg fun _ => Real.exp_nonneg _
  · intro i _
    exact single_centered_mgf (p i) t ht

private theorem raw_indicator_mgf {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf indicatorSum (indicatorLaw p) t ≤
      Real.exp ((∫ b, indicatorSum b ∂indicatorLaw p) * (Real.exp t - 1)) := by
  rw [indicatorSum_mean, mgf]
  have hsum (b : Fin m → Bool) : t * indicatorSum b = ∑ i, t * boolValue (b i) := by
    simp only [indicatorSum, boolValue, Finset.mul_sum]
  simp_rw [hsum, Real.exp_sum]
  unfold indicatorLaw
  rw [integral_fintype_prod_eq_prod (fun _ b => Real.exp (t * boolValue b))]
  rw [Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    exact integral_nonneg fun _ => Real.exp_nonneg _
  · intro i _
    rw [integral_bernoulliMeasure]
    simp only [boolValue, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      Real.exp_zero, smul_eq_mul]
    exact (show _ = (p i : ℝ) * (Real.exp t - 1) + 1 by ring).le.trans
      (Real.add_one_le_exp _)

private theorem indicator_deviation {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) (a : ℝ)
    (ha : 0 < a) :
    let law := indicatorLaw p
    let μ := ∫ b, indicatorSum b ∂law
    let v := variance indicatorSum law
    chance law {b | a ≤ |indicatorSum b - μ|} ≤
      if v = 0 then 0 else 2 * Real.exp (-(1 / 4 : ℝ) * min a (a ^ 2 / v)) := by
  let law := indicatorLaw p
  let μ := ∫ b, indicatorSum b ∂law
  let v := variance indicatorSum law
  let X : (Fin m → Bool) → ℝ := fun b => indicatorSum b - μ
  change chance law {b | a ≤ |X b|} ≤
    if v = 0 then 0 else 2 * Real.exp (-(1 / 4 : ℝ) * min a (a ^ 2 / v))
  by_cases hv : v = 0
  · have hLp : MemLp (indicatorSum (m := m)) 2 law := by
      apply MemLp.of_bound (Measurable.of_discrete : Measurable (indicatorSum (m := m))).aestronglyMeasurable m
      apply ae_of_all
      intro b
      have h0 : 0 ≤ indicatorSum b :=
        Finset.sum_nonneg fun i _ => by split <;> norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      calc
        indicatorSum b ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = _ := by simp
    have hAe := ae_eq_integral_of_variance_eq_zero hLp hv
    have hZero : law {b | a ≤ |X b|} = 0 := by
      have hnot : ∀ᵐ b ∂law, ¬ (a ≤ |X b|) := by
        filter_upwards [hAe] with b hb
        simp [X, μ, hb, ha.not_ge]
      simpa only [not_not] using ae_iff.mp hnot
    simp [hv, chance, measureReal_def, hZero]
  have hv0 : 0 < v := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv)
  rw [if_neg hv]
  let t : ℝ := min 1 (a / (2 * v))
  have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htv : t * v ≤ a / 2 := by
    have hle : t ≤ a / (2 * v) := min_le_right _ _
    have := (le_div_iff₀ (show 0 < 2 * v by positivity)).mp hle
    linarith
  have hta : min a (a ^ 2 / v) / 2 ≤ t * a := by
    dsimp [t]
    rw [min_mul_of_nonneg _ _ ha.le, one_mul]
    have h1 := min_le_left a (a ^ 2 / v)
    have h2 := min_le_right a (a ^ 2 / v)
    apply le_min
    · linarith
    · calc
        _ ≤ (a ^ 2 / v) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
        _ = _ := by ring
  have hExp : -t * a + t ^ 2 * v ≤ -(1 / 4 : ℝ) * min a (a ^ 2 / v) := by
    have h := mul_le_mul_of_nonneg_left htv ht0
    nlinarith
  have hup := measure_ge_le_exp_mul_mgf (X := X) (μ := law) a ht0 Integrable.of_finite
  have hdown := measure_le_le_exp_mul_mgf (X := X) (μ := law) (-a) (neg_nonpos.mpr ht0)
    Integrable.of_finite
  have hmgf := centered_indicator_mgf p t (by simpa [abs_of_nonneg ht0] using ht1)
  have hmgf' := centered_indicator_mgf p (-t) (by simpa [abs_of_nonneg ht0] using ht1)
  have hsplit : {b | a ≤ |X b|} = {b | X b ≤ -a} ∪ {b | a ≤ X b} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_union, le_abs]
    have heq : a ≤ -X b ↔ X b ≤ -a := by constructor <;> intro h <;> linarith
    rw [heq, or_comm]
  rw [hsplit]
  calc
    _ ≤ chance law {b | X b ≤ -a} + chance law {b | a ≤ X b} := measureReal_union_le _ _
    _ ≤ Real.exp (-(-t) * (-a)) * Real.exp ((-t) ^ 2 * v) +
          Real.exp (-t * a) * Real.exp (t ^ 2 * v) :=
      add_le_add (hdown.trans (mul_le_mul_of_nonneg_left hmgf' (Real.exp_nonneg _)))
        (hup.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)))
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, neg_neg, mul_neg, ← neg_mul, neg_sq, ← two_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)

private theorem indicator_upper_tail {m : ℕ} (p : Fin m → Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hu : (∫ b, indicatorSum b ∂indicatorLaw p) < u) :
    chance (indicatorLaw p) {b | u ≤ indicatorSum b} ≤
      (Real.exp 1 * (∫ b, indicatorSum b ∂indicatorLaw p) / u) ^ u := by
  let law := indicatorLaw p
  let μ := ∫ b, indicatorSum b ∂law
  have hsum (b : Fin m → Bool) : 0 ≤ indicatorSum b :=
    Finset.sum_nonneg fun i _ => by split <;> norm_num
  have hμ : 0 ≤ μ := integral_nonneg hsum
  have hu0 : 0 < u := hμ.trans_lt hu
  change chance law {b | u ≤ indicatorSum b} ≤ (Real.exp 1 * μ / u) ^ u
  rcases hμ.eq_or_lt with hμ | hμ
  · have hz := chance_le_integral_div (μ := law) hu0 Integrable.of_finite hsum
      (E := {b | u ≤ indicatorSum b}) (fun _ hb => hb)
    change chance law {b | u ≤ indicatorSum b} ≤ μ / u at hz
    simpa [← hμ, Real.zero_rpow hu0.ne'] using hz
  · let t := Real.log (u / μ)
    have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hμ).2 (by simpa using hu.le))
    have hratio : 0 < u / μ := div_pos hu0 hμ
    have he : Real.exp t = u / μ := Real.exp_log hratio
    have hlog : Real.log (Real.exp 1 * μ / u) = 1 - t := by
      rw [Real.log_div (mul_pos (Real.exp_pos _) hμ).ne' hu0.ne',
        Real.log_mul (Real.exp_pos _).ne' hμ.ne', Real.log_exp]
      dsimp [t]
      rw [Real.log_div hu0.ne' hμ.ne']
      ring
    calc
      _ ≤ Real.exp (-t * u) * mgf indicatorSum law t :=
        measure_ge_le_exp_mul_mgf _ ht Integrable.of_finite
      _ ≤ Real.exp (-t * u) * Real.exp (μ * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (raw_indicator_mgf p t) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.rpow_def_of_pos (by positivity), hlog, Real.exp_le_exp, he]
        have heq : μ * (u / μ) = u := by field_simp
        rw [mul_sub, heq]
        nlinarith

theorem bernoulli_proof : Statements.lem_bernoulli := by
  refine ⟨1 / 4, 1, by norm_num, by norm_num, fun m p => ⟨?_, ?_⟩⟩
  · exact indicator_deviation p
  · exact indicator_upper_tail p

end LuceCycles.Tier1
