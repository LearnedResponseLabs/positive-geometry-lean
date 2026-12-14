/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherBary
import Laminar.FisherCatchment

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

def fisher_faceCoords (μ : Fin 2 → ℝ) : Fin 4 → ℝ := ![0, μ 0, μ 1, 1 - μ 0 - μ 1]

lemma fisher_section_bary (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (s : ℝ) (μ : Fin 2 → ℝ) :
    bary y (sectionPoint y s μ) = ![s, (1-s)*μ 0, (1-s)*μ 1, (1-s)*(1-μ 0-μ 1)] := by
  let c : Fin 4 → ℝ := ![s, (1-s)*μ 0, (1-s)*μ 1, (1-s)*(1-μ 0-μ 1)]
  have hc : ∑ i, c i = 1 := by simp [c, Fin.sum_univ_succ]; ring
  have hp : ∑ i, c i • y i = sectionPoint y s μ := by
    simp [c, sectionPoint, Fin.sum_univ_succ, smul_add, mul_smul, add_assoc]
  rw [← hp]
  funext i
  exact fisher_bary_combination y hy c hc i

lemma fisher_section_sink (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (s : ℝ) (μ : Fin 2 → ℝ) (i : Fin 4) (hi : i ≠ 0) :
    bary y (sectionPoint y s μ) i = (1-s) * fisher_faceCoords μ i := by
  rw [fisher_section_bary y hy]
  fin_cases i <;> simp_all [fisher_faceCoords]

lemma fisher_section_catch (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 0) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (μ : Fin 2 → ℝ) (hμ : μ ∈ paramTriangle) :
    sectionPoint y s μ ∈ catchment y w i ↔
      ∀ j, j ≠ 0 → fisher_faceCoords μ i / w i ≤ fisher_faceCoords μ j / w j := by
  have hp : 0 < 1-s := sub_pos.mpr hs1
  constructor
  · intro hx j hj
    have hh := hx.2 j hj
    rw [fisher_section_sink y hy s μ i hi, fisher_section_sink y hy s μ j hj,
      mul_div_assoc, mul_div_assoc] at hh
    exact (mul_le_mul_iff_right₀ hp).mp hh
  · intro hh
    constructor
    · intro j
      rw [fisher_section_bary y hy]
      rcases hμ with ⟨h0, h1, h2⟩
      fin_cases j
      · exact hs0
      · exact mul_nonneg hp.le h0
      · exact mul_nonneg hp.le h1
      · exact mul_nonneg hp.le (by linarith)
    · intro j hj
      rw [fisher_section_sink y hy s μ i hi, fisher_section_sink y hy s μ j hj,
        mul_div_assoc, mul_div_assoc]
      exact (mul_le_mul_iff_right₀ hp).mpr (hh j hj)

lemma fisher_share_compare (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin 4) (u v : ℝ) :
    u / w i ≤ v / w j ↔ (w j / sinkWeight w) * u ≤ (w i / sinkWeight w) * v := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (fisher_sinkWeight_pos w hw), div_le_div_iff₀ (hw i) (hw j)]
  simp only [mul_comm]

lemma fisher_section_set_1 (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 1} =
      {μ : Fin 2 → ℝ | 0 ≤ (μ 0) ∧
        (w 2 / sinkWeight w) * (μ 0) ≤ (w 1 / sinkWeight w) * (μ 1) ∧
        (w 3 / sinkWeight w) * (μ 0) ≤ (w 1 / sinkWeight w) * (1-μ 0-μ 1)} := by
  ext μ
  have hW := fisher_sinkWeight_pos w hw
  have hpos (i) : 0 < w i / sinkWeight w := div_pos (hw i) hW
  constructor
  · rintro ⟨hμ, hh⟩
    have hh' := (fisher_section_catch y hy w 1 (by decide) s hs0 hs1 μ hμ).mp hh
    have h1 := (fisher_share_compare w hw 1 2 _ _).mp (hh' 2 (by decide))
    have h2 := (fisher_share_compare w hw 1 3 _ _).mp (hh' 3 (by decide))
    simp only [fisher_faceCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2
    refine ⟨?_, h1, h2⟩
    exact hμ.1
  · rintro ⟨h0, h1, h2⟩
    have hp1 := hpos 1
    have hz : 0 ≤ (μ 1) := by
      nlinarith [mul_nonneg (hpos 2).le h0]
    have ht : 0 ≤ (1-μ 0-μ 1) := by
      nlinarith [mul_nonneg (hpos 3).le h0]
    have hμ : μ ∈ paramTriangle := by
      constructor
      · linarith
      constructor <;> linarith
    refine ⟨hμ, (fisher_section_catch y hy w 1 (by decide) s hs0 hs1 μ hμ).mpr ?_⟩
    intro l hl
    apply (fisher_share_compare w hw 1 l _ _).mpr
    fin_cases l <;> simp_all [fisher_faceCoords]

lemma fisher_section_set_2 (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 2} =
      {μ : Fin 2 → ℝ | 0 ≤ (μ 1) ∧
        (w 1 / sinkWeight w) * (μ 1) ≤ (w 2 / sinkWeight w) * (μ 0) ∧
        (w 3 / sinkWeight w) * (μ 1) ≤ (w 2 / sinkWeight w) * (1-μ 0-μ 1)} := by
  ext μ
  have hW := fisher_sinkWeight_pos w hw
  have hpos (i) : 0 < w i / sinkWeight w := div_pos (hw i) hW
  constructor
  · rintro ⟨hμ, hh⟩
    have hh' := (fisher_section_catch y hy w 2 (by decide) s hs0 hs1 μ hμ).mp hh
    have h1 := (fisher_share_compare w hw 2 1 _ _).mp (hh' 1 (by decide))
    have h2 := (fisher_share_compare w hw 2 3 _ _).mp (hh' 3 (by decide))
    simp only [fisher_faceCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2
    refine ⟨?_, h1, h2⟩
    exact hμ.2.1
  · rintro ⟨h0, h1, h2⟩
    have hp1 := hpos 2
    have hz : 0 ≤ (μ 0) := by
      nlinarith [mul_nonneg (hpos 1).le h0]
    have ht : 0 ≤ (1-μ 0-μ 1) := by
      nlinarith [mul_nonneg (hpos 3).le h0]
    have hμ : μ ∈ paramTriangle := by
      constructor
      · linarith
      constructor <;> linarith
    refine ⟨hμ, (fisher_section_catch y hy w 2 (by decide) s hs0 hs1 μ hμ).mpr ?_⟩
    intro l hl
    apply (fisher_share_compare w hw 2 l _ _).mpr
    fin_cases l <;> simp_all [fisher_faceCoords]

lemma fisher_section_set_3 (y : Fin 4 → Fin 3 → ℝ) (hy : (homog y).det ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    {μ | μ ∈ paramTriangle ∧ sectionPoint y s μ ∈ catchment y w 3} =
      {μ : Fin 2 → ℝ | 0 ≤ (1-μ 0-μ 1) ∧
        (w 1 / sinkWeight w) * (1-μ 0-μ 1) ≤ (w 3 / sinkWeight w) * (μ 0) ∧
        (w 2 / sinkWeight w) * (1-μ 0-μ 1) ≤ (w 3 / sinkWeight w) * (μ 1)} := by
  ext μ
  have hW := fisher_sinkWeight_pos w hw
  have hpos (i) : 0 < w i / sinkWeight w := div_pos (hw i) hW
  constructor
  · rintro ⟨hμ, hh⟩
    have hh' := (fisher_section_catch y hy w 3 (by decide) s hs0 hs1 μ hμ).mp hh
    have h1 := (fisher_share_compare w hw 3 1 _ _).mp (hh' 1 (by decide))
    have h2 := (fisher_share_compare w hw 3 2 _ _).mp (hh' 2 (by decide))
    simp only [fisher_faceCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2
    refine ⟨?_, h1, h2⟩
    have := hμ.2.2
    linarith
  · rintro ⟨h0, h1, h2⟩
    have hp1 := hpos 3
    have hz : 0 ≤ (μ 0) := by
      nlinarith [mul_nonneg (hpos 1).le h0]
    have ht : 0 ≤ (μ 1) := by
      nlinarith [mul_nonneg (hpos 2).le h0]
    have hμ : μ ∈ paramTriangle := by
      constructor
      · linarith
      constructor <;> linarith
    refine ⟨hμ, (fisher_section_catch y hy w 3 (by decide) s hs0 hs1 μ hμ).mpr ?_⟩
    intro l hl
    apply (fisher_share_compare w hw 3 l _ _).mpr
    fin_cases l <;> simp_all [fisher_faceCoords]

end Laminar
