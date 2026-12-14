/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DualCircuits
import Laminar.DualFixtures

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar.DualFixtures
open Laminar
set_option maxRecDepth 8192
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

lemma dual_lamQuad_gp : GeneralPosition lamQuad := by
  have ht : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (homog ![lamQuad a,lamQuad b,lamQuad c]).det ≠ 0 := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [dual_homog_plane_det,lamQuad] at *
  apply (generalPosition_iff_orient_ne_zero (by norm_num) lamQuad).mpr
  intro s hs
  have he : lamQuad ∘ s = ![lamQuad (s 0),lamQuad (s 1),lamQuad (s 2)] := by
    ext i j; fin_cases i <;> rfl
  change (homog (lamQuad ∘ s)).det ≠ 0
  rw [he]
  exact ht _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))

lemma dual_lamQuad_circuit : cellCircuit lamQuad = ![3,-1,2,-4] := by
  have h0 : lamQuad ∘ (0 : Fin 4).succAbove = ![lamQuad 1,lamQuad 2,lamQuad 3] := by
    ext i j; fin_cases i <;> rfl
  have h1 : lamQuad ∘ (1 : Fin 4).succAbove = ![lamQuad 0,lamQuad 2,lamQuad 3] := by
    ext i j; fin_cases i <;> rfl
  have h2 : lamQuad ∘ (2 : Fin 4).succAbove = ![lamQuad 0,lamQuad 1,lamQuad 3] := by
    ext i j; fin_cases i <;> rfl
  have h3 : lamQuad ∘ (3 : Fin 4).succAbove = ![lamQuad 0,lamQuad 1,lamQuad 2] := by
    ext i j; fin_cases i <;> rfl
  ext i
  change (-1:ℝ) ^ (i:ℕ) * (homog (lamQuad ∘ i.succAbove)).det = (![3,-1,2,-4] : Fin 4 → ℝ) i
  fin_cases i
  · change (-1:ℝ) ^ 0 * (homog (lamQuad ∘ (0 : Fin 4).succAbove)).det = 3
    rw [h0]
    norm_num [dual_homog_plane_det,lamQuad]
  · change (-1:ℝ) ^ 1 * (homog (lamQuad ∘ (1 : Fin 4).succAbove)).det = (-1)
    rw [h1]
    norm_num [dual_homog_plane_det,lamQuad]
  · change (-1:ℝ) ^ 2 * (homog (lamQuad ∘ (2 : Fin 4).succAbove)).det = 2
    rw [h2]
    norm_num [dual_homog_plane_det,lamQuad]
  · change (-1:ℝ) ^ 3 * (homog (lamQuad ∘ (3 : Fin 4).succAbove)).det = (-4)
    rw [h3]
    norm_num [dual_homog_plane_det,lamQuad]

lemma dual_lamQuad_neg : negSide lamQuad = {1,3} := by
  ext i
  fin_cases i <;> norm_num [negSide,dual_lamQuad_circuit,Fin.ext_iff]

lemma dual_lamQuad_sum (x : Fin 2 → ℝ) (hx : x ∈ interior (hull lamQuad)) (hgen : Generic lamQuad x) :
    dualVolume (hull lamQuad) x = simplexForm ![lamQuad 0,lamQuad 2,lamQuad 3] x +
      simplexForm ![lamQuad 0,lamQuad 1,lamQuad 2] x := by
  have h := (dualVolume_circuit_two lamQuad dual_lamQuad_gp x hx hgen).2
  rw [dual_lamQuad_neg,Finset.sum_pair (by decide : (1:Fin 4) ≠ 3)] at h
  have h1 : lamQuad ∘ (1 : Fin 4).succAbove = ![lamQuad 0,lamQuad 2,lamQuad 3] := by
    ext i j; fin_cases i <;> rfl
  have h3 : lamQuad ∘ (3 : Fin 4).succAbove = ![lamQuad 0,lamQuad 1,lamQuad 2] := by
    ext i j; fin_cases i <;> rfl
  simpa only [h1,h3] using h

lemma dual_lamQuad_denominators (x : Fin 2 → ℝ) (hgen : Generic lamQuad x) :
    x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ 1+x 0-x 1 ≠ 0 ∧ 4-2*x 0-x 1 ≠ 0 ∧ x 1-2*x 0 ≠ 0 := by
  have h03 := hgen ![0,3] (by decide +kernel)
  have h01 := hgen ![0,1] (by decide +kernel)
  have h23 := hgen ![2,3] (by decide +kernel)
  have h12 := hgen ![1,2] (by decide +kernel)
  have h02 := hgen ![0,2] (by decide +kernel)
  norm_num [dual_homog_plane_det,lamQuad,Function.comp_def,Fin.snoc,Fin.castLT,Fin.lt_def,Fin.ext_iff] at h03 h01 h23 h12 h02
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact h03
  · intro h; apply h01; simp [h]
  · convert h23 using 1 <;> ring
  · convert h12 using 1 <;> ring
  · convert h02 using 1 <;> ring


lemma dual_lamQuad_functions (x : Fin 2 → ℝ) :
    simplexForm ![lamQuad 0,lamQuad 2,lamQuad 3] x =
      1 / (x 0 * (x 1-2*x 0) * (1+x 0-x 1)) ∧
    simplexForm ![lamQuad 0,lamQuad 1,lamQuad 2] x =
      8 / (x 1 * (2*x 0-x 1) * (4-2*x 0-x 1)) := by
  constructor
  · let y := ![lamQuad 0,lamQuad 2,lamQuad 3]
    have hd : (homog y).det=1 := by norm_num [y,dual_homog_plane_det,lamQuad]
    have hb (i : Fin 3) : (homog (Function.update y i x)).det / (homog y).det =
        (![1+x 0-x 1,x 0,x 1-2*x 0] : Fin 3 → ℝ) i := by
      fin_cases i <;> norm_num [y,dual_homog_plane_det,lamQuad,Function.update,Fin.ext_iff] <;> ring
    change simplexForm y x = _
    rw [simplexForm_eq_bary]
    simp_rw [hb]
    rw [hd]
    simp [Fin.prod_univ_succ]
    ring
  · let y := ![lamQuad 0,lamQuad 1,lamQuad 2]
    have hd : (homog y).det=4 := by norm_num [y,dual_homog_plane_det,lamQuad]
    have hb (i : Fin 3) : (homog (Function.update y i x)).det / (homog y).det =
        (![(4-2*x 0-x 1)/4,(2*x 0-x 1)/4,x 1/2] : Fin 3 → ℝ) i := by
      fin_cases i <;> norm_num [y,dual_homog_plane_det,lamQuad,Function.update,Fin.ext_iff] <;> ring
    change simplexForm y x = _
    rw [simplexForm_eq_bary]
    simp_rw [hb]
    rw [hd]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    norm_num
    ring

theorem lamQuad_dualVolume (x : Fin 2 → ℝ) (hx : x ∈ interior (hull lamQuad)) (hgen : Generic lamQuad x) :
    dualVolume (hull lamQuad) x =
      (4 + 4 * x 0 - x 1) / (x 0 * x 1 * (1 + x 0 - x 1) * (4 - 2 * x 0 - x 1)) := by
  rw [dual_lamQuad_sum x hx hgen, (dual_lamQuad_functions x).1, (dual_lamQuad_functions x).2]
  obtain ⟨hx0,hx1,hA,hB,hC⟩ := dual_lamQuad_denominators x hgen
  have hD : 2*x 0-x 1 ≠ 0 := by intro h; apply hC; linarith
  have hsign : 2*x 0-x 1 = -(x 1-2*x 0) := by ring
  rw [hsign]
  generalize heA : 1+x 0-x 1 = A at *
  generalize heB : 4-2*x 0-x 1 = B at *
  generalize heC : x 1-2*x 0 = C at *
  field_simp [hx0,hx1,hA,hB,hC]
  rw [← heA,← heB,← heC]
  ring

end Laminar.DualFixtures
