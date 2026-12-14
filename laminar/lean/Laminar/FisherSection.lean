/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherCatchment
import Laminar.FisherSectionBridge

noncomputable section
open scoped Matrix
open Finset MeasureTheory
namespace Laminar

lemma fisher_triangle_image_one (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) :
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ b * x 0 ≤ a * x 1 ∧ c * x 0 ≤ a * (1 - x 0 - x 1)} =
      (fun t : Fin 2 → ℝ => ![a * t 0, b * t 0 + t 1]) '' paramTriangle := by
  ext x
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 0 / a, x 1 - b * (x 0 / a)], ?_, ?_⟩
    · change 0 ≤ x 0 / a ∧ 0 ≤ x 1 - b * (x 0 / a) ∧ x 0 / a + (x 1 - b * (x 0 / a)) ≤ 1
      have hh : a * (x 0 / a) = x 0 := mul_div_cancel₀ _ (ne_of_gt ha)
      refine ⟨div_nonneg h0 ha.le, ?_, ?_⟩ <;> nlinarith
    · ext i
      fin_cases i <;> simp <;> field_simp <;> ring
  · rintro ⟨t, ht, rfl⟩
    rcases ht with ⟨h0, h1, h2⟩
    change 0 ≤ a * t 0 ∧ b * (a * t 0) ≤ a * (b * t 0 + t 1) ∧
      c * (a * t 0) ≤ a * (1 - a * t 0 - (b * t 0 + t 1))
    refine ⟨mul_nonneg ha.le h0, ?_, ?_⟩
    · nlinarith [mul_nonneg ha.le h1]
    · have ht := mul_nonneg ha.le (show 0 ≤ 1 - t 0 - t 1 by linarith)
      have he : c = 1-a-b := by linarith
      rw [he]
      nlinarith

lemma fisher_triangle_image_two (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) :
    {x : Fin 2 → ℝ | 0 ≤ x 1 ∧ a * x 1 ≤ b * x 0 ∧ c * x 1 ≤ b * (1 - x 0 - x 1)} =
      (fun t : Fin 2 → ℝ => ![t 0 + a * t 1, b * t 1]) '' paramTriangle := by
  ext x
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 0 - a * (x 1 / b), x 1 / b], ?_, ?_⟩
    · change 0 ≤ x 0 - a * (x 1 / b) ∧ 0 ≤ x 1 / b ∧ (x 0 - a * (x 1 / b)) + x 1 / b ≤ 1
      have hh : b * (x 1 / b) = x 1 := mul_div_cancel₀ _ (ne_of_gt hb)
      refine ⟨?_, div_nonneg h0 hb.le, ?_⟩ <;> nlinarith
    · ext i
      fin_cases i <;> simp <;> field_simp <;> ring
  · rintro ⟨t, ht, rfl⟩
    rcases ht with ⟨h0, h1, h2⟩
    change 0 ≤ b * t 1 ∧ a * (b * t 1) ≤ b * (t 0 + a * t 1) ∧
      c * (b * t 1) ≤ b * (1 - (t 0 + a * t 1) - b * t 1)
    refine ⟨mul_nonneg hb.le h1, ?_, ?_⟩
    · nlinarith [mul_nonneg hb.le h0]
    · have ht := mul_nonneg hb.le (show 0 ≤ 1 - t 0 - t 1 by linarith)
      have he : c = 1-a-b := by linarith
      rw [he]
      nlinarith

lemma fisher_triangle_image_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = 1) :
    {x : Fin 2 → ℝ | 0 ≤ 1 - x 0 - x 1 ∧ a * (1 - x 0 - x 1) ≤ c * x 0 ∧
      b * (1 - x 0 - x 1) ≤ c * x 1} =
      (fun t : Fin 2 → ℝ => ![(1-a) * t 0 - a * t 1 + a, -b * t 0 + (1-b) * t 1 + b]) '' paramTriangle := by
  ext x
  constructor
  · rintro ⟨h0, h1, h2⟩
    let q := (1 - x 0 - x 1) / c
    have hq : c * q = 1 - x 0 - x 1 := mul_div_cancel₀ _ (ne_of_gt hc)
    refine ⟨![x 0 - a * q, x 1 - b * q], ?_, ?_⟩
    · change 0 ≤ x 0 - a * q ∧ 0 ≤ x 1 - b * q ∧ (x 0 - a * q) + (x 1 - b * q) ≤ 1
      have hq0 : 0 ≤ q := div_nonneg h0 hc.le
      constructor
      · nlinarith
      constructor
      · nlinarith
      · nlinarith
    · ext i
      fin_cases i
      · change (1-a)*(x 0-a*q)-a*(x 1-b*q)+a = x 0
        linear_combination -a * hq + a*q*hs
      · change -b*(x 0-a*q)+(1-b)*(x 1-b*q)+b = x 1
        linear_combination -b * hq + b*q*hs
  · rintro ⟨t, ht, rfl⟩
    rcases ht with ⟨h0, h1, h2⟩
    have he : 1 - ((1-a)*t 0-a*t 1+a) - (-b*t 0+(1-b)*t 1+b) = c*(1-t 0-t 1) := by
      have he : c = 1-a-b := by linarith
      rw [he]
      nlinarith
    change 0 ≤ 1 - ((1-a)*t 0-a*t 1+a) - (-b*t 0+(1-b)*t 1+b) ∧
      a * (1 - ((1-a)*t 0-a*t 1+a) - (-b*t 0+(1-b)*t 1+b)) ≤ c*((1-a)*t 0-a*t 1+a) ∧
      b * (1 - ((1-a)*t 0-a*t 1+a) - (-b*t 0+(1-b)*t 1+b)) ≤ c*(-b*t 0+(1-b)*t 1+b)
    simp only [he]
    refine ⟨mul_nonneg hc.le (by linarith), ?_, ?_⟩
    · nlinarith [mul_nonneg hc.le h0]
    · nlinarith [mul_nonneg hc.le h1]

lemma fisher_triangle_measure (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    volume ((fun x => M *ᵥ x + b) '' paramTriangle) =
      ENNReal.ofReal |M.det| * volume paramTriangle := by
  have he : (fun x => M *ᵥ x + b) '' paramTriangle =
      (fun x => x + b) '' (Matrix.toLin' M '' paramTriangle) := by
    rw [Set.image_image]
    rfl
  rw [he, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin']

theorem section_share (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0) (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i)
    (i : Fin 4) (hi : i ≠ 0) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    MeasureTheory.volume {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w i} =
      ENNReal.ofReal (w i / sinkWeight w) * MeasureTheory.volume paramTriangle := by
  let a := w 1 / sinkWeight w
  let b := w 2 / sinkWeight w
  let c := w 3 / sinkWeight w
  have hW := fisher_sinkWeight_pos w hw
  have ha : 0 < a := div_pos (hw 1) hW
  have hb : 0 < b := div_pos (hw 2) hW
  have hc : 0 < c := div_pos (hw 3) hW
  have hs : a + b + c = 1 := by
    dsimp [a, b, c]
    rw [← add_div, ← add_div]
    exact div_self (ne_of_gt hW)
  fin_cases i
  · exact False.elim (hi rfl)
  · change volume {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 1} = ENNReal.ofReal a * volume paramTriangle
    rw [fisher_section_set_1 y hy w hw s hs0 hs1,
      fisher_triangle_image_one a b c ha hb hc hs]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,0; b,1]
    have hf : (fun t : Fin 2 → ℝ => ![a*t 0,b*t 0+t 1]) = fun t => M *ᵥ t + 0 := by
      ext t k
      fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [hf, fisher_triangle_measure]
    simp [M, Matrix.det_fin_two, abs_of_pos ha, a]
  · change volume {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 2} = ENNReal.ofReal b * volume paramTriangle
    rw [fisher_section_set_2 y hy w hw s hs0 hs1,
      fisher_triangle_image_two a b c ha hb hc hs]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1,a; 0,b]
    have hf : (fun t : Fin 2 → ℝ => ![t 0+a*t 1,b*t 1]) = fun t => M *ᵥ t + 0 := by
      ext t k
      fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [hf, fisher_triangle_measure]
    simp [M, Matrix.det_fin_two, abs_of_pos hb, b]
  · change volume {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 3} = ENNReal.ofReal c * volume paramTriangle
    rw [fisher_section_set_3 y hy w hw s hs0 hs1,
      fisher_triangle_image_three a b c ha hb hc hs]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1-a,-a; -b,1-b]
    have hf : (fun t : Fin 2 → ℝ => ![(1-a)*t 0-a*t 1+a,-b*t 0+(1-b)*t 1+b]) =
        fun t => M *ᵥ t + ![a,b] := by
      ext t k
      fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    have hd : M.det = c := by
      simp [M, Matrix.det_fin_two]
      nlinarith
    rw [hf, fisher_triangle_measure, hd, abs_of_pos hc]

end Laminar
