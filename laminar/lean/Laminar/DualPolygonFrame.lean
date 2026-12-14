/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualPolygonGeometry
import Laminar.DualFixtures
import Laminar.DualStack

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar
open DualFixtures
attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

lemma dual_orient_plane_tuple {n : ℕ} (X : Config n 2) (a b c : Fin n) :
    orient X ![a,b,c] = (homog ![X a,X b,X c]).det := by
  unfold orient
  congr 1
  ext i j
  fin_cases i <;> rfl

lemma dual_plane_swap (a b c : Fin 2 → ℝ) :
    (homog ![a,b,c]).det= -(homog ![a,c,b]).det := by
  simp [dual_homog_plane_det]
  ring

lemma dual_plane_update (a b c x : Fin 2 → ℝ) :
    (homog (Function.update ![a,b,c] 0 x)).det=(homog ![x,b,c]).det ∧
    (homog (Function.update ![a,b,c] 1 x)).det=(homog ![a,x,c]).det ∧
    (homog (Function.update ![a,b,c] 2 x)).det=(homog ![a,b,x]).det := by
  constructor
  · congr 1; ext i j; fin_cases i <;> rfl
  constructor <;> congr 1 <;> ext i j <;> fin_cases i <;> rfl

lemma dual_signed_div_nonneg {d a D : ℝ} (hd : d ≠ 0) (ha : 0 ≤ d*a) (hD : 0 < d*D) :
    0 ≤ a/D := by
  have h := div_nonneg ha hD.le
  rwa [mul_div_mul_left _ _ hd] at h

lemma dual_signed_div_nonpos {d a D : ℝ} (hd : d ≠ 0) (ha : d*a ≤ 0) (hD : 0 < d*D) :
    a/D ≤ 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg ha hD.le
  rwa [mul_div_mul_left _ _ hd] at h

lemma dual_triangle_injective {n : ℕ} (a b c : Fin n) (hab : a < b) (hbc : b < c) :
    Function.Injective (![a,b,c] : Fin 3 → Fin n) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  all_goals omega

/-- Every old vertex lies in the backward cone of the last ear, in weighted-slack coordinates. -/
lemma dual_polygon_ear_support {m : ℕ} (X : Config (m+4) 2) (d : ℝ)
    (hpos : ∀ a b c : Fin (m+4), a < b → b < c → 0 < d * orient X ![a,b,c]) :
    let b : Fin (m+4) := (Fin.last (m+2)).castSucc
    let v : Fin (m+4) := Fin.last (m+3)
    let y : Fin 3 → Fin 2 → ℝ := ![X 0,X b,X v]
    (homog y).det ≠ 0 ∧
    ∀ p ∈ Set.range (X ∘ Fin.castSucc),
      bary y p 2 ≤ 0 ∧ ∀ i, i ≠ (2:Fin 3) → 0 ≤ bary y p i := by
  dsimp only
  let b : Fin (m+4) := (Fin.last (m+2)).castSucc
  let v : Fin (m+4) := Fin.last (m+3)
  let y : Fin 3 → Fin 2 → ℝ := ![X 0,X b,X v]
  have h0b : (0 : Fin (m+4)) < b := by dsimp [b]; exact_mod_cast Nat.zero_lt_succ (m+1)
  have hbv : b < v := by change m+2 < m+3; omega
  have hDy : 0 < d*(homog y).det := by
    simpa only [dual_orient_plane_tuple] using hpos 0 b v h0b hbv
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp hDy.ne').1
  have hD : (homog y).det ≠ 0 := (mul_ne_zero_iff.mp hDy.ne').2
  refine ⟨hD,?_⟩
  rintro p ⟨r,rfl⟩
  let a : Fin (m+4) := r.castSucc
  have hab : a ≤ b := by change r.val ≤ m+2; omega
  have hav : a < v := hab.trans_lt hbv
  have hβ0 : 0 ≤ bary y (X a) 0 := by
    rw [bary,(dual_plane_update (X 0) (X b) (X v) (X a)).1]
    apply dual_signed_div_nonneg hd _ hDy
    by_cases hab' : a=b
    · rw [hab']
      simp [dual_homog_plane_det]
    · have h := hpos a b v (lt_of_le_of_ne hab hab') hbv
      rw [dual_orient_plane_tuple] at h
      exact h.le
  have hβ1 : 0 ≤ bary y (X a) 1 := by
    rw [bary,(dual_plane_update (X 0) (X b) (X v) (X a)).2.1]
    apply dual_signed_div_nonneg hd _ hDy
    by_cases ha0 : a=0
    · rw [ha0]; simp [dual_homog_plane_det]
    · have h := hpos 0 a v (Fin.pos_iff_ne_zero.mpr ha0) hav
      rw [dual_orient_plane_tuple] at h
      exact h.le
  have hβ2 : bary y (X a) 2 ≤ 0 := by
    rw [bary,(dual_plane_update (X 0) (X b) (X v) (X a)).2.2]
    apply dual_signed_div_nonpos hd _ hDy
    by_cases ha0 : a=0
    · rw [ha0]; simp [dual_homog_plane_det]
    by_cases hab' : a=b
    · rw [hab']; simp [dual_homog_plane_det] <;> ring_nf <;> norm_num
    have h := hpos 0 a b (Fin.pos_iff_ne_zero.mpr ha0) (lt_of_le_of_ne hab hab')
    rw [dual_orient_plane_tuple] at h
    rw [dual_plane_swap]
    nlinarith
  refine ⟨hβ2,?_⟩
  intro i hi
  fin_cases i
  · exact hβ0
  · exact hβ1
  · exact False.elim (hi rfl)

end Laminar
