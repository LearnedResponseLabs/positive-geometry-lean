/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualBasic
import Laminar.FormsCramer
import Laminar.FormsBasic

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Linear part of the tail of the weighted facet slack coordinates. -/
def dualSlackMatrix (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fun i => -bary y x i.succ) * Matrix.of (fun i j => y i.succ j - x j)

lemma dual_slack_sum (y : Fin (k+1) → Fin k → ℝ) (x z : Fin k → ℝ)
    (hD : (homog y).det ≠ 0) :
    ∑ i, bary y x i * (1 - ∑ j, z j * (y i j - x j)) = 1 := by
  have hs : ∑ i, bary y x i = 1 := forms_bary_sum y x hD
  have hw (j : Fin k) : ∑ i, bary y x i * (y i j - x j) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    have hp := congrFun (forms_bary_point y x hD) j
    simpa [bary, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mpr hp
  simp_rw [mul_sub, mul_one, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, hs, Finset.sum_comm]
  have he : ∀ j, (∑ i, bary y x i * (z j * y i j - z j * x j)) = 0 := by
    intro j
    simp_rw [← mul_sub]
    simp_rw [mul_left_comm (bary y x _) (z j), ← Finset.mul_sum, hw, mul_zero]
  simp [he]

lemma dual_slack_apply (y : Fin (k+1) → Fin k → ℝ) (x z : Fin k → ℝ) (i : Fin k) :
    bary y x i.succ + (dualSlackMatrix y x).mulVec z i =
      bary y x i.succ * (1 - ∑ j, z j * (y i.succ j - x j)) := by
  simp only [dualSlackMatrix, Matrix.diagonal_mul, Matrix.of_apply, Matrix.mulVec, dotProduct]
  have he : (∑ j, -bary y x i.succ * (y i.succ j - x j) * z j) =
      -bary y x i.succ * (∑ j, z j * (y i.succ j - x j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

/-- The polar is carried exactly to the corner simplex by weighted slack coordinates. -/
lemma dual_polar_eq_slack_preimage (y : Fin (k+1) → Fin k → ℝ) (x : Fin k → ℝ)
    (hD : (homog y).det ≠ 0)
    (hx : ∀ i, 0 < (homog (Function.update y i x)).det / (homog y).det) :
    polarAt (convexHull ℝ (Set.range y)) x =
      (fun z => (fun i : Fin k => bary y x i.succ) + (dualSlackMatrix y x).mulVec z) ⁻¹'
        cornerSimplex k := by
  have hμ (i) : 0 < bary y x i := hx i
  rw [polarAt_convexHull]
  ext z
  let s : Fin (k+1) → ℝ := fun i => bary y x i * (1 - ∑ j, z j * (y i j - x j))
  have hs : ∑ i, s i = 1 := dual_slack_sum y x z hD
  have h0 : s 0 = 1 - ∑ i : Fin k, s i.succ := by
    rw [Fin.sum_univ_succ] at hs
    linarith
  have he (i : Fin (k+1)) : 0 ≤ s i ↔ ∑ j, z j * (y i j - x j) ≤ 1 := by
    dsimp [s]
    rw [mul_nonneg_iff_of_pos_left (hμ i)]
    exact sub_nonneg
  simp only [Set.mem_preimage, cornerSimplex, Set.mem_setOf_eq, Pi.add_apply, dual_slack_apply]
  constructor
  · intro hz
    refine ⟨fun i => (he i.succ).mpr (hz _ ⟨i.succ, rfl⟩), ?_⟩
    have := (he 0).mpr (hz _ ⟨0, rfl⟩)
    change ∑ i : Fin k, s i.succ ≤ 1
    linarith
  · rintro ⟨htail, hsum⟩ p ⟨i, rfl⟩
    apply (he i).mp
    refine Fin.cases ?_ (fun j => htail j) i
    rw [h0]
    exact sub_nonneg.mpr hsum

end Laminar
