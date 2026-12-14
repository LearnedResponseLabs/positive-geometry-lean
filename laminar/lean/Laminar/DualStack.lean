/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCapMeasure

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
variable {k : ℕ}

/-- Replacing a facet vertex by the apex and moving the last row changes the sign. -/
lemma dual_facet_swap (u : Fin k → Fin k → ℝ) (v p : Fin k → ℝ) (i : Fin k) :
    (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) p)).det =
      -(homog (Function.update (Fin.snoc (α := fun _ => Fin k → ℝ) u v) i.castSucc p)).det := by
  have h := forms_det_update_swap (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u v))
    (Fin.last k) i.castSucc (Fin.castSucc_lt_last i).ne.symm (Fin.cons 1 p)
  have hr : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u v)) (Fin.last k) = Fin.cons 1 v := by
    ext j
    simp [homog]
  rw [hr] at h
  simpa only [← forms_homog_update, forms_update_snoc_last, ← Fin.snoc_update] using h

/-- Same-side products retain their sign after division by a fixed nonzero determinant. -/
lemma dual_div_nonneg_of_same_side {a b D : ℝ} (h : 0 ≤ a * b) (hb : 0 < b / D) :
    0 ≤ a / D := by
  rcases div_pos_iff.mp hb with hb | hb
  · exact div_nonneg (nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h) hb.1) hb.2.le
  · exact div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right (by simpa [mul_comm] using h) hb.1) hb.2.le

lemma dual_div_nonpos_of_opposite_side {a b D : ℝ} (h : 0 ≤ a * b) (hb : b / D < 0) :
    a / D ≤ 0 := by
  rcases div_neg_iff.mp hb with hb | hb
  · exact div_nonpos_of_nonneg_of_nonpos (nonneg_of_mul_nonneg_right (by simpa [mul_comm] using h) hb.1) hb.2.le
  · exact div_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonneg_right (by simpa [mul_comm] using h) hb.1) hb.2.le


theorem dualVolume_stack (S : Set (Fin k → ℝ)) (u : Fin k → Fin k → ℝ) (v x : Fin k → ℝ)
    (hu : ∀ i, u i ∈ S) (hx : x ∈ interior (convexHull ℝ S))
    (hF : ∀ p ∈ S, 0 ≤ (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u p)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det)
    (hFx : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det ≠ 0)
    (hv : (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u v)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u x)).det < 0)
    (hnew : ∀ i, ∀ p ∈ S, 0 ≤ (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) p)).det *
      (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) x)).det)
    (hnewx : ∀ i, (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) x)).det ≠ 0) :
    dualVolume (convexHull ℝ (insert v S)) x =
      dualVolume (convexHull ℝ S) x + simplexForm (Fin.snoc (α := fun _ => Fin k → ℝ) u v) x := by
  let y := Fin.snoc (α := fun _ => Fin k → ℝ) u v
  let D := (homog y).det
  let F := fun p : Fin k → ℝ => (homog (Fin.snoc (α := fun _ => Fin k → ℝ) u p)).det
  let G := fun (i : Fin k) (p : Fin k → ℝ) =>
    (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (Function.update u i v) p)).det
  have hD : D ≠ 0 := (mul_ne_zero_iff.mp (ne_of_lt hv)).1
  have hq : bary y x (Fin.last k) < 0 := by
    change (homog (Function.update y (Fin.last k) x)).det / D < 0
    rw [show Function.update y (Fin.last k) x = Fin.snoc (α := fun _ => Fin k → ℝ) u x from
      forms_update_snoc_last u v x]
    rcases mul_neg_iff.mp hv with h | h
    · exact div_neg_of_neg_of_pos h.2 h.1
    · exact div_neg_of_pos_of_neg h.2 h.1
  have hGi (i : Fin k) : G i (u i) = -D := by
    dsimp [G, D, y]
    rw [dual_facet_swap]
    congr 2
    rw [show u i = (Fin.snoc (α := fun _ => Fin k → ℝ) u v) i.castSucc by simp,
      Function.update_eq_self]
  have hpos (i : Fin k) : 0 < bary y x i.castSucc := by
    have h := hnew i (u i) (hu i)
    change 0 ≤ G i (u i) * G i x at h
    rw [hGi] at h
    have hg : G i x ≠ 0 := hnewx i
    have hprod : 0 < -G i x * D := by
      have hn : -G i x * D ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hg) hD
      have hh : 0 ≤ -G i x * D := by nlinarith
      exact lt_of_le_of_ne hh (Ne.symm hn)
    have he : (homog (Function.update y i.castSucc x)).det = -G i x := by
      have he := dual_facet_swap u v x i
      change G i x = -(homog (Function.update y i.castSucc x)).det at he
      linarith
    change (homog (Function.update y i.castSucc x)).det / D > 0
    rw [he]
    exact (div_pos_iff.mpr (mul_pos_iff.mp hprod))
  have hS (p : Fin k → ℝ) (hp : p ∈ S) :
      bary y p (Fin.last k) ≤ 0 ∧ ∀ i, i ≠ Fin.last k → 0 ≤ bary y p i := by
    constructor
    · have hqx : F x / D < 0 := by
        simpa only [bary, y, forms_update_snoc_last, F, D] using hq
      have h := dual_div_nonpos_of_opposite_side (a := F p) (b := F x) (D := D) (hF p hp) hqx
      simpa only [bary, y, forms_update_snoc_last, F, D] using h
    · intro i hi
      obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have he (p : Fin k → ℝ) : (homog (Function.update y j.castSucc p)).det = -G j p := by
        have he := dual_facet_swap u v p j
        change G j p = -(homog (Function.update y j.castSucc p)).det at he
        linarith
      have hs := hnew j p hp
      change 0 ≤ G j p * G j x at hs
      have hbx := hpos j
      change 0 < (homog (Function.update y j.castSucc x)).det / D at hbx
      rw [he x] at hbx
      change 0 ≤ (homog (Function.update y j.castSucc p)).det / D
      rw [he p]
      exact dual_div_nonneg_of_same_side (by nlinarith) hbx
  have h := dual_volume_cap S y x hD (Fin.last k) hq
    (fun i hi => by
      obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      exact hpos j)
    (fun i hi => by
      obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa [y] using hu j) hS hx
  simpa only [y, Fin.snoc_last] using h

end Laminar
