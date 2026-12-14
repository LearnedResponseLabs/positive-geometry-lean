/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! # Laminar, layer 6 (batch 3): the model plane

The model of the glued quadrilaterals is a convex polygon with corners on the parabola `t ↦ (t, t²)` of the plane
`EuclideanSpace ℝ (Fin 2)`. This module holds the plane, the parabola, the orientation `omg` of three of its points,
and the elementary facts used by every later module. -/

noncomputable section
namespace Laminar

/-- The model plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The point of the plane with coordinates `x, y`. -/
def mk2 (x y : ℝ) : Pl := !₂[x, y]

@[simp] lemma mk2_zero (x y : ℝ) : (mk2 x y) 0 = x := by simp [mk2]
@[simp] lemma mk2_one (x y : ℝ) : (mk2 x y) 1 = y := by simp [mk2]

lemma pl_ext {u v : Pl} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> simpa

/-- The parabola. -/
def parab (t : ℝ) : Pl := mk2 t (t ^ 2)

@[simp] lemma parab_zero (t : ℝ) : (parab t) 0 = t := by simp [parab]
@[simp] lemma parab_one (t : ℝ) : (parab t) 1 = t ^ 2 := by simp [parab]

/-- Twice the signed area of three points of the parabola: positive when they are in counterclockwise order. -/
def omg (a b c : ℝ) : ℝ := (b - a) * (c - a) * (c - b)

lemma omg_cyc (a b c : ℝ) : omg a b c = omg b c a := by unfold omg; ring
lemma omg_swap (a b c : ℝ) : omg a b c = - omg a c b := by unfold omg; ring
lemma omg_swap_left (a b c : ℝ) : omg a b c = - omg b a c := by unfold omg; ring

lemma omg_ne {a b c : ℝ} (h : 0 < omg a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [omg] at h

lemma omg_ne_neg {a b c : ℝ} (h : omg a b c < 0) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [omg] at h

/-- Splitting: a point `s` on the right of the chord `a → b` and a point `v` on its left are in the cyclic order
`a, s, b, v`. -/
lemma omg_split {a b v s : ℝ} (hv : 0 < omg a b v) (hs : omg a b s < 0) :
    0 < omg a s v ∧ 0 < omg s b v := by
  unfold omg at *
  rcases lt_trichotomy a b with hab | hab | hab
  · have hba : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 < (v - a) * (v - b) := by
      have : 0 < (b - a) * ((v - a) * (v - b)) := by nlinarith
      exact (mul_pos_iff_of_pos_left hba).mp this
    have h2 : (s - a) * (s - b) < 0 := by
      have : (b - a) * ((s - a) * (s - b)) < 0 := by nlinarith
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hba.le hh]
    have hs1 : a < s ∧ s < b := by
      by_contra hh
      rw [not_and_or] at hh
      rcases hh with hh | hh <;> push Not at hh <;> nlinarith
    rcases lt_or_gt_of_ne (show v ≠ a from fun e => by simp [e] at h1) with hva | hva
    · -- v < a
      have : v - b < 0 := by linarith
      constructor <;> nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hva) (sub_neg.mpr (show v < s by linarith)),
        mul_pos_of_neg_of_neg (sub_neg.mpr (show v < s by linarith)) this]
    · have hvb : b < v := by
        by_contra hh; push Not at hh
        nlinarith
      constructor <;> nlinarith [mul_pos (sub_pos.mpr hs1.1) (sub_pos.mpr hva),
        mul_pos (sub_pos.mpr hs1.2) (sub_pos.mpr (show s < v by linarith))]
  · subst hab; simp at hv
  · have hba : b - a < 0 := sub_neg.mpr hab
    have h1 : (v - a) * (v - b) < 0 := by
      have : (b - a) * ((v - a) * (v - b)) > 0 := by nlinarith
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hba.le (by nlinarith : (b - a) ≤ 0), mul_nonpos_of_nonpos_of_nonneg hba.le hh]
    have h2 : 0 < (s - a) * (s - b) := by
      have : (b - a) * ((s - a) * (s - b)) < 0 := by nlinarith
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hba.le hh]
    have hvab : b < v ∧ v < a := by
      by_contra hh
      rw [not_and_or] at hh
      rcases hh with hh | hh <;> push Not at hh <;> nlinarith
    rcases lt_or_gt_of_ne (show s ≠ a from fun e => by simp [e] at h2) with hsa | hsa
    · have hsb : s < b := by
        by_contra hh; push Not at hh
        nlinarith
      constructor <;> nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hsa) (sub_neg.mpr (show v < a from hvab.2)),
        mul_pos (sub_pos.mpr hsb) (sub_pos.mpr (show s < v by linarith)),
        mul_pos (sub_pos.mpr (show s < v by linarith)) (sub_pos.mpr hvab.1)]
    · constructor <;> nlinarith [mul_pos (sub_pos.mpr hsa) (sub_pos.mpr (show 0 < a - v from sub_pos.mpr hvab.2)),
        mul_pos (sub_pos.mpr (show v < s by linarith)) (sub_pos.mpr (show 0 < v - b from sub_pos.mpr hvab.1)),
        mul_pos (sub_pos.mpr (show v < s by linarith)) (sub_pos.mpr hsa)]


/-! ## Affine functions on the plane -/

/-- The affine function `α x + β y + γ` of the plane. -/
def aff (α β γ : ℝ) (z : Pl) : ℝ := α * z 0 + β * z 1 + γ

lemma aff_comb (α β γ : ℝ) (u v : Pl) {a b : ℝ} (hab : a + b = 1) :
    aff α β γ (a • u + b • v) = a * aff α β γ u + b * aff α β γ v := by
  have : γ = γ * (a + b) := by rw [hab]; ring
  simp only [aff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination this

lemma convex_aff_nonneg (α β γ : ℝ) : Convex ℝ {z : Pl | 0 ≤ aff α β γ z} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  rw [aff_comb α β γ u v hab]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

lemma convex_aff_nonpos (α β γ : ℝ) : Convex ℝ {z : Pl | aff α β γ z ≤ 0} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  rw [aff_comb α β γ u v hab]
  nlinarith [mul_nonneg ha (neg_nonneg.mpr hu), mul_nonneg hb (neg_nonneg.mpr hv)]

/-- The directed chord function of the parabola through the parameters `A, B`: it is `omg A B t` at the point of
parameter `t`, vanishes on the chord, and is positive on the left of `A → B`. -/
def chordL (A B : ℝ) (z : Pl) : ℝ := (B - A) * (z 1 - (A + B) * z 0 + A * B)

lemma chordL_eq (A B : ℝ) : chordL A B = aff (-((B - A) * (A + B))) (B - A) ((B - A) * (A * B)) := by
  ext z; simp only [chordL, aff]; ring

@[simp] lemma chordL_parab (A B t : ℝ) : chordL A B (parab t) = omg A B t := by
  simp only [chordL, omg, parab_zero, parab_one]; ring

lemma convex_chordL_nonneg (A B : ℝ) : Convex ℝ {z : Pl | 0 ≤ chordL A B z} := by
  rw [chordL_eq]; exact convex_aff_nonneg _ _ _

lemma convex_chordL_nonpos (A B : ℝ) : Convex ℝ {z : Pl | chordL A B z ≤ 0} := by
  rw [chordL_eq]; exact convex_aff_nonpos _ _ _

lemma chordL_comb (A B : ℝ) (u v : Pl) {a b : ℝ} (hab : a + b = 1) :
    chordL A B (a • u + b • v) = a * chordL A B u + b * chordL A B v := by
  rw [chordL_eq]; exact aff_comb _ _ _ u v hab

/-! ## Three points of the parabola are affinely independent -/

lemma par3_indep {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) {d₁ d₂ d₃ : ℝ}
    (hs : d₁ + d₂ + d₃ = 0) (hx : d₁ * t₁ + d₂ * t₂ + d₃ * t₃ = 0)
    (hy : d₁ * t₁ ^ 2 + d₂ * t₂ ^ 2 + d₃ * t₃ ^ 2 = 0) : d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  have h3 : d₃ = -d₁ - d₂ := by linarith
  subst h3
  have e1 : d₁ * (t₁ - t₃) + d₂ * (t₂ - t₃) = 0 := by linarith
  have e2 : d₁ * (t₁ - t₃) * (t₁ - t₂) = 0 := by
    have : d₁ * (t₁ ^ 2 - t₃ ^ 2) + d₂ * (t₂ ^ 2 - t₃ ^ 2) = 0 := by linarith
    linear_combination this - (t₂ + t₃) * e1
  have hd1 : d₁ = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd (by linarith : t₁ = t₃) h13
    · exact absurd (by linarith : t₁ = t₂) h12
  subst hd1
  have : d₂ = 0 := by
    have : d₂ * (t₂ - t₃) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linarith : t₂ = t₃) h23
  subst this
  simp

/-! ## A point of a segment splits it -/

lemma segment_split {y u w z : Pl} (hw : w ∈ segment ℝ y u) (hz : z ∈ segment ℝ y u) :
    z ∈ segment ℝ y w ∨ z ∈ segment ℝ w u := by
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩ := hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  -- parameters along y → u are `b₀` and `b`
  rcases le_total b b₀ with h | h
  · left
    by_cases h0 : b₀ = 0
    · have : b = 0 := le_antisymm (h0 ▸ h) hb
      subst this
      have : a = 1 := by linarith
      subst this
      simp only [zero_smul, add_zero, one_smul]
      exact left_mem_segment _ _ _
    · have hb0 : 0 < b₀ := lt_of_le_of_ne hb₀ (Ne.symm h0)
      refine ⟨1 - b / b₀, b / b₀, ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hb0]; exact h
      · positivity
      · have ha' : a = 1 - b := by linarith
        have ha₀' : a₀ = 1 - b₀ := by linarith
        subst ha' ha₀'
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring
  · right
    by_cases h1 : b₀ = 1
    · have : b = 1 := le_antisymm (by linarith) (h1 ▸ h)
      subst this
      have : a = 0 := by linarith
      subst this
      have ha₀' : a₀ = 0 := by linarith
      subst ha₀'
      simp only [zero_smul, zero_add, one_smul]
      exact right_mem_segment _ _ _
    · have hb1 : b₀ < 1 := lt_of_le_of_ne (by linarith) h1
      have hpos : 0 < 1 - b₀ := by linarith
      refine ⟨(1 - b) / (1 - b₀), (b - b₀) / (1 - b₀), ?_, ?_, ?_, ?_⟩
      · have : 0 ≤ 1 - b := by linarith
        positivity
      · have : 0 ≤ b - b₀ := by linarith
        positivity
      · field_simp; ring
      · have ha' : a = 1 - b := by linarith
        have ha₀' : a₀ = 1 - b₀ := by linarith
        subst ha' ha₀'
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        ring

end Laminar
