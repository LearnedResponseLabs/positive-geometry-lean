-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Statements.Section03
import LuceCycles.Tier1.CycleFacts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Rev

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LuceCycles.Tier1

private noncomputable def finishChance (x : ℝ) : ℝ := 1 - Real.exp (-Real.exp x)

private theorem finishChance_mem (x : ℝ) : finishChance x ∈ Set.Icc (0 : ℝ) 1 := by
  have h : Real.exp (-Real.exp x) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.mpr (Real.exp_nonneg _))
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (Real.exp_nonneg _)⟩

private theorem rankCount_variance (n : ℕ) (arr : Arrangement) (d u : ℝ) :
    variance (rankCount u) (clocksLaw n arr d) =
      ∑ i : Fin n, finishChance (u - eta arr d i) * (1 - finishChance (u - eta arr d i)) := by
  classical
  let X : ℝ → ℝ := (Set.Iic (Real.exp u)).indicator (fun _ => 1)
  have hm : Measurable X := measurable_const.indicator measurableSet_Iic
  let μ (i : Fin n) := expMeasure (rate arr d i)
  letI (i : Fin n) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasure_expMeasure (Real.exp_pos _)
  have hX (i : Fin n) : MemLp X 2 (μ i) := by
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Set.Iic (Real.exp u) <;> simp [X, hx]
  have heq : (rankCount u : Clocks n → ℝ) = (∑ i : Fin n, fun t : Clocks n => X (t i)) := by
    funext t
    simp only [rankCount, Finset.sum_apply, X, Set.indicator, Set.mem_Iic]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    norm_cast
  change variance (rankCount u) (Measure.pi μ) = _
  rw [heq, variance_sum_pi hX]
  apply Finset.sum_congr rfl
  intro i _
  have hmean : (∫ t, X t ∂μ i) = finishChance (u - eta arr d i) := by
    rw [integral_event (μ := μ i) measurableSet_Iic]
    change (μ i).real _ = _
    rw [← cdf_eq_real]
    change cdf (expMeasure (rate arr d i)) (Real.exp u) = _
    rw [cdf_expMeasure_eq (r := rate arr d i) (Real.exp_pos _), if_pos (Real.exp_nonneg _)]
    simp only [finishChance, rate]
    rw [← Real.exp_add, show -eta arr d i + u = u - eta arr d i by ring]
  rw [variance_eq_sub (hX i), hmean]
  have hsq : X ^ 2 = X := by
    funext t
    change X t ^ 2 = X t
    by_cases ht : t ∈ Set.Iic (Real.exp u) <;> simp [X, ht]
  rw [hsq, hmean]
  ring

private theorem sum_geometric_distances {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f s)
    {d : ℝ} (hd : slopeRange d) :
    (∑ i ∈ s, Real.exp (-(f i : ℝ) * d)) ≤ 2 * width d := by
  have hr0 := Real.exp_nonneg (-d)
  have hr1 : Real.exp (-d) < 1 := by simpa using neg_neg_of_pos hd.1
  have hrprod : Real.exp (-d) * (1 + d) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    simpa [add_comm] using Real.add_one_le_exp d
  calc
    _ = ∑ j ∈ s.image f, Real.exp (-d) ^ j := by
      rw [Finset.sum_image (fun _ hx _ hy hxy => hf hx hy hxy)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ ∑' j : ℕ, Real.exp (-d) ^ j :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => by positivity)
    _ = (1 - Real.exp (-d))⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ (1 + d) / d := by
      apply (le_div_iff₀ hd.1).2
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (sub_pos.mpr hr1)).2
      nlinarith
    _ ≤ 2 * width d := mul_le_mul_of_nonneg_right (by linarith [hd.2])
      (inv_nonneg.mpr hd.1.le)

private theorem linear_grid_errors (n : ℕ) (d u : ℝ)
    (hd : slopeRange d) (hu : 0 ≤ u) (hu' : u ≤ span n d) :
    |(∑ i : Fin n, finishChance (u - d * (i : ℕ))) - u / d| ≤ 5 * width d ∧
      (∑ i : Fin n, finishChance (u - d * (i : ℕ)) *
        (1 - finishChance (u - d * (i : ℕ)))) ≤ 5 * width d := by
  classical
  let p (i : Fin n) := finishChance (u - d * (i : ℕ))
  let q := ⌊u / d⌋₊
  have hu0 : 0 ≤ u / d := div_nonneg hu hd.1.le
  have hq : (q : ℝ) ≤ u / d := Nat.floor_le hu0
  have hq' : u / d < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqmul : (q : ℝ) * d ≤ u := (le_div_iff₀ hd.1).mp hq
  have hqmul' : u < ((q : ℝ) + 1) * d := (div_lt_iff₀ hd.1).mp hq'
  have hqn : q < n := by
    have h : u / d ≤ (n : ℝ) - 1 :=
      (div_le_iff₀ hd.1).2 (by simpa [span, mul_comm] using hu')
    exact_mod_cast (show (q : ℝ) < (n : ℝ) by linarith)
  let L : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) ≤ q
  have hL (i : Fin n) : i ∈ L ↔ (i : ℕ) ≤ q := by simp [L]
  have hR (i : Fin n) : i ∈ Lᶜ ↔ q < (i : ℕ) := by simp [L, not_le]
  have hcard : L.card = q + 1 := by
    rw [← Finset.card_range (q + 1)]
    apply Finset.card_bij (s := L) (t := Finset.range (q + 1)) (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hL i).1 hi))
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, (hL _).2 (by exact Nat.le_of_lt_succ hj'), rfl⟩
  have hleft : (∑ i ∈ L, (1 - p i)) ≤ 2 * width d := by
    calc
      _ ≤ ∑ i ∈ L, Real.exp (-((q - (i : ℕ) : ℕ) : ℝ) * d) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (hL i).1 hi
        dsimp [p, finishChance]
        rw [sub_sub_cancel, Nat.cast_sub hi']
        apply Real.exp_le_exp.mpr
        have h := Real.add_one_le_exp (u - d * (i : ℕ))
        linarith
      _ ≤ _ := by
        apply sum_geometric_distances L (fun i => q - (i : ℕ)) _ hd
        intro i hi j hj hij
        apply Fin.ext
        have hi' := (hL i).1 hi
        have hj' := (hL j).1 hj
        change q - (i : ℕ) = q - (j : ℕ) at hij
        omega
  have hright : (∑ i ∈ Lᶜ, p i) ≤ 2 * width d := by
    calc
      _ ≤ ∑ i ∈ Lᶜ, Real.exp (-(((i : ℕ) - (q + 1) : ℕ) : ℝ) * d) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Nat.succ_le_of_lt ((hR i).1 hi)
        dsimp [p, finishChance]
        rw [Nat.cast_sub hi', Nat.cast_succ]
        have hexp := Real.add_one_le_exp (-Real.exp (u - d * (i : ℕ)))
        calc
          _ ≤ Real.exp (u - d * (i : ℕ)) := by linarith
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        apply sum_geometric_distances Lᶜ (fun i => (i : ℕ) - (q + 1)) _ hd
        intro i hi j hj hij
        apply Fin.ext
        have hi' := (hR i).1 hi
        have hj' := (hR j).1 hj
        change (i : ℕ) - (q + 1) = (j : ℕ) - (q + 1) at hij
        omega
  have hw : 1 ≤ width d := by
    rw [width, ← one_div]
    exact (le_div_iff₀ hd.1).2 (by simpa using hd.2)
  change |(∑ i, p i) - u / d| ≤ _ ∧ (∑ i, p i * (1 - p i)) ≤ _
  constructor
  · have hcount : (∑ i, p i) - u / d =
        ((q : ℝ) + 1 - u / d) - (∑ i ∈ L, (1 - p i)) + ∑ i ∈ Lᶜ, p i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
        Nat.cast_add, Nat.cast_one, ← Finset.sum_add_sum_compl L p]
      ring
    rw [hcount]
    have hp (i : Fin n) := finishChance_mem (u - d * (i : ℕ))
    have hleft0 : 0 ≤ ∑ i ∈ L, (1 - p i) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hp i).2
    have hright0 : 0 ≤ ∑ i ∈ Lᶜ, p i := Finset.sum_nonneg fun i _ => (hp i).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [← Finset.sum_add_sum_compl L (fun i => p i * (1 - p i))]
    have hp (i : Fin n) := finishChance_mem (u - d * (i : ℕ))
    have hl : (∑ i ∈ L, p i * (1 - p i)) ≤ ∑ i ∈ L, (1 - p i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hp i).2) (hp i).2
    have hr : (∑ i ∈ Lᶜ, p i * (1 - p i)) ≤ ∑ i ∈ Lᶜ, p i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (hp i).1 (sub_le_self _ (hp i).1)
    linarith

private theorem sum_eta {n : ℕ} (arr : Arrangement) (d : ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin n, f (eta arr d i)) = ∑ i : Fin n, f (d * (i : ℕ)) := by
  cases arr
  · rfl
  · have h (i : Fin n) : eta .fastLast d i = d * ((Fin.revPerm i : Fin n) : ℕ) := by
      simp only [eta, Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub (Nat.succ_le_of_lt i.isLt), Nat.cast_succ]
      ring
    simp_rw [h]
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin n => f (d * (i : ℕ)))

theorem centring_proof : Statements.lem_centring := by
  refine ⟨5, fun n d u arr _ hd hu hu' => ?_⟩
  have hm : rankMean n arr d u =
      ∑ i : Fin n, finishChance (u - d * (i : ℕ)) :=
    sum_eta arr d (fun x => finishChance (u - x))
  rw [hm, rankCount_variance, sum_eta arr d
    (fun x => finishChance (u - x) * (1 - finishChance (u - x)))]
  exact linear_grid_errors n d u hd hu hu'

end LuceCycles.Tier1
