/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherDefs
import Laminar.FixtureProofs

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma fisher_triple_det (y : Fin 4 → Fin 3 → ℝ) :
    (y 1 - y 0) ⬝ᵥ crossProduct (y 2 - y 0) (y 3 - y 0) = (homog y).det := by
  have hh := Fixtures.orient_three y (fun i => i)
  change (homog y).det = _ at hh
  rw [hh]
  simp [dotProduct, crossProduct, Fin.sum_univ_succ]
  ring

lemma fisher_triArea_norm (p q r : Fin 3 → ℝ) :
    triArea p q r = ‖(WithLp.toLp 2 (crossProduct (q - p) (r - p)) : EuclideanSpace ℝ (Fin 3))‖ / 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [triArea, Real.norm_eq_abs, sq_abs]

theorem source_area_lt (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) :
    faceArea y 0 < faceArea y 1 + faceArea y 2 + faceArea y 3 := by
  let u := y 1 - y 0
  let v := y 2 - y 0
  let z := y 3 - y 0
  let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (crossProduct v z)
  let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (crossProduct u z)
  let C : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (crossProduct u v)
  have hA : u ⬝ᵥ (fun i => A i) = (homog y).det := fisher_triple_det y
  have hB : u ⬝ᵥ (fun i => B i) = 0 := by
    simp [B, dotProduct, crossProduct, Fin.sum_univ_succ]
    ring
  have hBA : v ⬝ᵥ (fun i => B i) = -(homog y).det := by
    rw [← hA]
    simp [A, B, dotProduct, crossProduct, Fin.sum_univ_succ]
    ring
  have hBn : B ≠ 0 := by
    intro hb
    rw [hb] at hBA
    simp at hBA
    exact hy hBA
  have hnormB : 0 < ‖B‖ := norm_pos_iff.mpr hBn
  have hne : ‖A + -B‖ ≠ ‖A‖ + ‖-B‖ := by
    intro he
    have hc := norm_add_eq_iff_real.mp he
    have hh := congrArg (fun f : EuclideanSpace ℝ (Fin 3) => u ⬝ᵥ (fun i => f i)) hc
    have hl : u ⬝ᵥ (fun i => (‖-B‖ • A) i) = ‖B‖ * (u ⬝ᵥ (fun i => A i)) := by
      simp [dotProduct]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hr : u ⬝ᵥ (fun i => (‖A‖ • -B) i) = -‖A‖ * (u ⬝ᵥ (fun i => B i)) := by
      simp [dotProduct]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hl, hr, hA, hB, mul_zero] at hh
    exact (mul_ne_zero (ne_of_gt hnormB) hy) hh
  have hstrict : ‖A + -B‖ < ‖A‖ + ‖B‖ := by
    have hh := lt_of_le_of_ne (norm_add_le A (-B)) hne
    simpa using hh
  have hface : (WithLp.toLp 2 (crossProduct (y 2 - y 1) (y 3 - y 1)) : EuclideanSpace ℝ (Fin 3)) =
      A + -B + C := by
    ext i
    fin_cases i <;> simp [A, B, C, u, v, z, crossProduct] <;> ring
  have htotal : ‖A + -B + C‖ < ‖A‖ + ‖B‖ + ‖C‖ := by
    linarith [norm_add_le (A + -B) C]
  have f0 : faceArea y 0 = ‖A + -B + C‖ / 2 := by
    change triArea (y 1) (y 2) (y 3) = _
    rw [fisher_triArea_norm, hface]
  have f1 : faceArea y 1 = ‖A‖ / 2 := by
    change triArea (y 0) (y 2) (y 3) = _
    exact fisher_triArea_norm _ _ _
  have f2 : faceArea y 2 = ‖B‖ / 2 := by
    change triArea (y 0) (y 1) (y 3) = _
    exact fisher_triArea_norm _ _ _
  have f3 : faceArea y 3 = ‖C‖ / 2 := by
    change triArea (y 0) (y 1) (y 2) = _
    exact fisher_triArea_norm _ _ _
  rw [f0, f1, f2, f3]
  linarith

end Laminar
