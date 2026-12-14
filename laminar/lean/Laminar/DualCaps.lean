/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualSigned

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- The bounded region determined by nonnegative weighted slacks. -/
def dualSlackRegion (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  (fun z => (fun i : Fin k => bary y x i.succ) + (dualSlackMatrix y x).mulVec z) ⁻¹'
    cornerSimplex k

lemma dual_slack_region_iff (y : Fin (k+1) → Fin k → ℝ) (x z : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) :
    z ∈ dualSlackRegion y x ↔ ∀ i, 0 ≤ bary y x i * (1 - ∑ j, z j * (y i j - x j)) := by
  let s : Fin (k+1) → ℝ := fun i => bary y x i * (1 - ∑ j, z j * (y i j - x j))
  have hs : ∑ i, s i = 1 := dual_slack_sum y x z hD
  have h0 : s 0 = 1 - ∑ i : Fin k, s i.succ := by
    rw [Fin.sum_univ_succ] at hs
    linarith
  simp only [dualSlackRegion, Set.mem_preimage, cornerSimplex, Set.mem_setOf_eq,
    Pi.add_apply, dual_slack_apply]
  change ((∀ i : Fin k, 0 ≤ s i.succ) ∧ (∑ i : Fin k, s i.succ) ≤ 1) ↔ ∀ i, 0 ≤ s i
  constructor
  · rintro ⟨ht, hsum⟩ i
    refine Fin.cases ?_ (fun j => ht j) i
    rw [h0]
    exact sub_nonneg.mpr hsum
  · intro h
    refine ⟨fun i => h i.succ, ?_⟩
    have := h 0
    rw [h0] at this
    linarith

/-- Barycentric reconstruction commutes with pairing against a vector. -/
lemma dual_bary_pair (y : Fin (k+1) → Fin k → ℝ) (p x z : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) :
    ∑ i, bary y p i * (∑ j, z j * (y i j - x j)) = ∑ j, z j * (p j - x j) := by
  have hs : ∑ i, bary y p i = 1 := forms_bary_sum y p hD
  have hw (j : Fin k) : ∑ i, bary y p i * (y i j - x j) = p j - x j := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    have hp := congrFun (forms_bary_point y p hD) j
    simpa [bary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· - x j) hp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_left_comm (bary y p _) (z j), ← Finset.mul_sum, hw]

/-- One negative barycentric coordinate reverses exactly one of the polar constraints. -/
lemma dual_slack_region_one_negative (y : Fin (k+1) → Fin k → ℝ) (x z : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) (q : Fin (k+1)) (hq : bary y x q < 0)
    (hpos : ∀ i, i ≠ q → 0 < bary y x i) :
    z ∈ dualSlackRegion y x ↔
      (∀ i, i ≠ q → ∑ j, z j * (y i j - x j) ≤ 1) ∧
        1 ≤ ∑ j, z j * (y q j - x j) := by
  rw [dual_slack_region_iff y x z hD]
  constructor
  · intro h
    constructor
    · intro i hi
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (hpos i hi)).mp (h i))
    · have := h q
      have : 1 - ∑ j, z j * (y q j - x j) ≤ 0 := by nlinarith
      linarith
  · rintro ⟨h,hqz⟩ i
    by_cases hi : i = q
    · subst i
      exact mul_nonneg_of_nonpos_of_nonpos hq.le (by linarith)
    · exact mul_nonneg (hpos i hi).le (sub_nonneg.mpr (h i hi))

/-- A cap cut off by a visible vertex is the bounded weighted-slack simplex. -/
lemma dual_cap_eq_region (S : Set (Fin k → ℝ)) (y : Fin (k+1) → Fin k → ℝ)
    (x : Fin k → ℝ) (hD : (homog y).det ≠ 0) (q : Fin (k+1))
    (hq : bary y x q < 0) (hpos : ∀ i, i ≠ q → 0 < bary y x i)
    (hy : ∀ i, i ≠ q → y i ∈ S)
    (hS : ∀ p ∈ S, bary y p q ≤ 0 ∧ ∀ i, i ≠ q → 0 ≤ bary y p i) :
    polarAt S x ∩ {z | 1 ≤ ∑ j, z j * (y q j - x j)} = dualSlackRegion y x := by
  ext z
  rw [dual_slack_region_one_negative y x z hD q hq hpos]
  constructor
  · rintro ⟨hz,hqz⟩
    exact ⟨fun i hi => hz _ (hy i hi), hqz⟩
  · rintro ⟨hz,hqz⟩
    refine ⟨?_, hqz⟩
    intro p hp
    have hc := hS p hp
    have hnonneg : 0 ≤ ∑ i, bary y p i * (1 - ∑ j, z j * (y i j - x j)) := by
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : i = q
      · subst i
        exact mul_nonneg_of_nonpos_of_nonpos hc.1 (by linarith)
      · exact mul_nonneg (hc.2 i hi) (sub_nonneg.mpr (hz i hi))
    have he : (∑ i, bary y p i * (1 - ∑ j, z j * (y i j - x j))) =
        1 - ∑ j, z j * (p j - x j) := by
      calc
        _ = (∑ i, bary y p i) - ∑ i, bary y p i * (∑ j, z j * (y i j - x j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [show (∑ i, bary y p i) = 1 from forms_bary_sum y p hD,
            dual_bary_pair y p x z hD]
    rw [he] at hnonneg
    linarith

end Laminar
