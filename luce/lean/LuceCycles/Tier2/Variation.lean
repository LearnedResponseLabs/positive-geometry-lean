-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Tier2.FiniteLaw

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LuceCycles.Tier2

theorem finiteTV_uniform_of_ratio {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsProbabilityMeasure μ]
    {S : Set α} (hS : SupportedBy μ S) {ε : ℝ}
    (hratio : ∀ x ∈ S, ∀ y ∈ S, RatioBound (Real.exp ε) (chance μ {x}) (chance μ {y})) :
    finiteTV μ (uniformOn S) ≤ 1 - Real.exp (-ε) := by
  classical
  let ν := uniformOn S
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn S.toFinite (support_nonempty hS)
  let p : α → ℝ := fun x => chance μ {x}
  let q : α → ℝ := fun x => chance ν {x}
  have hmass : ∑ x ∈ S.toFinite.toFinset, p x = 1 := by
    change (∑ x ∈ S.toFinite.toFinset, chance μ {x}) = 1
    rw [← chance_sum]
    simpa [chance] using chance_inter_support hS (Set.univ : Set α)
  have heavg (x : α) (hx : x ∈ S) :
      1 ≤ (S.ncard : ℝ) * (Real.exp ε * p x) := by
    calc
      1 = ∑ y ∈ S.toFinite.toFinset, p y := hmass.symm
      _ ≤ ∑ _y ∈ S.toFinite.toFinset, Real.exp ε * p x :=
        Finset.sum_le_sum fun y hy => (hratio x hx y ((Set.Finite.mem_toFinset S.toFinite).1 hy)).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S S.toFinite]
  have hε : 0 ≤ ε := by
    have hex : ∃ x ∈ S.toFinite.toFinset, 0 < p x := by
      by_contra! h
      have hsum := Finset.sum_nonpos h
      linarith
    obtain ⟨x, hx, hxp⟩ := hex
    have h := (hratio x ((Set.Finite.mem_toFinset S.toFinite).1 hx) x ((Set.Finite.mem_toFinset S.toFinite).1 hx)).1
    have hone : 1 ≤ Real.exp ε := by
      apply (mul_le_mul_iff_left₀ hxp).1
      simpa [p, mul_comm] using h
    exact Real.exp_le_exp.mp ((Real.exp_zero).trans_le hone)
  have hlow (x : α) : Real.exp (-ε) * q x ≤ p x := by
    by_cases hx : x ∈ S
    · have hcard : 0 < (S.ncard : ℝ) := by exact_mod_cast (support_nonempty hS).ncard_pos
      have hq : q x = 1 / S.ncard := by
        have hinter : S ∩ {x} = {x} := by
          ext y
          simp +contextual [hx]
        simp [q, ν, chance_uniform, hinter]
      rw [hq, Real.exp_neg, ← div_eq_inv_mul, div_div]
      apply (div_le_iff₀ (mul_pos hcard (Real.exp_pos ε))).2
      calc
        1 ≤ (S.ncard : ℝ) * (Real.exp ε * p x) := heavg x hx
        _ = _ := by ring
    · have hinter : S ∩ {x} = ∅ := by
        ext y
        simp +contextual [hx]
      have hz : q x = 0 := by simp [q, ν, chance_uniform, hinter]
      simp [hz, p, chance, measureReal_nonneg]
  have hpoint (x : α) :
      |p x - q x| ≤ p x + q x - 2 * (Real.exp (-ε) * q x) := by
    have hlo := hlow x
    have hq : Real.exp (-ε) * q x ≤ q x := by
      have hc : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_le_of_le_one_left (measureReal_nonneg (μ := ν)) hc
    rw [abs_le]
    constructor <;> linarith
  have hp : ∑ x, p x = 1 := by
    simp [p, chance]
  have hq : ∑ x, q x = 1 := by
    simp [q, chance]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset α)) => hpoint x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, mul_one] at hsum
  change (∑ x, |p x - q x|) / 2 ≤ _
  linarith

end LuceCycles.Tier2
