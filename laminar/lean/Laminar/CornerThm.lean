/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CornerPlane

/-! # Laminar, layer 6 (batch 4): `prop:corner`, the first two statements -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- The condition of `prop:corner` is the vector model's condition on straddling triples. -/
lemma cornerCond_iff {X : Config n 3} {u v : Fin n} {g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (c : Fin n → Bool)
    (hc : c u ≠ c v) (hg : CornerHyp X u v g) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    CornerCond X c u v t ↔
      ∀ i ∈ cornerLabels u v, ∀ j ∈ cornerLabels u v, ∀ k ∈ cornerLabels u v,
        0 < det3 (X v - X u) (cornerVec X u v t i) (cornerVec X u v t j) →
        0 < det3 (X v - X u) (cornerVec X u v t j) (cornerVec X u v t k) →
        cornerSg c v i = cornerSg c v k → cornerSg c v j = -cornerSg c v i →
        0 < cornerSg c v j * det3 (cornerVec X u v t i) (cornerVec X u v t k) (cornerVec X u v t j) := by
  -- the key: for a straddling triple, the product in `CornerCond` is a positive multiple of `sg j * D`
  have key : ∀ i ∈ cornerLabels u v, ∀ j ∈ cornerLabels u v, ∀ k ∈ cornerLabels u v,
      0 < det3 (X v - X u) (cornerVec X u v t i) (cornerVec X u v t j) →
      0 < det3 (X v - X u) (cornerVec X u v t j) (cornerVec X u v t k) →
      ∃ m : ℝ, 0 < m ∧
        det4 (edgePt X u v t) (X i) (X k) (X j) * det4 (edgePt X u v t) (X i) (X k) (X (colourEnd c u v j)) =
          m * (cornerSg c v j * det3 (cornerVec X u v t i) (cornerVec X u v t k) (cornerVec X u v t j)) := by
    intro i hi j hj k hk h1 h2
    have hDd := model_Dd_pos (cornerHyp_normal hg) (cornerHyp_gamma hg t hi) (cornerHyp_gamma hg t hj)
      (cornerHyp_gamma hg t hk) h1 h2
    obtain ⟨ρ, hρ, hvec⟩ := colourEnd_vec (X := X) c hc ht j
    refine ⟨ρ * det3 (cornerVec X u v t i) (cornerVec X u v t k) (X v - X u), mul_pos hρ hDd, ?_⟩
    rw [det4_eq_det3, det4_eq_det3]
    have e1 : X i - edgePt X u v t = cornerVec X u v t i := rfl
    have e2 : X k - edgePt X u v t = cornerVec X u v t k := rfl
    have e3 : X j - edgePt X u v t = cornerVec X u v t j := rfl
    rw [e1, e2, e3, hvec, det3_smul_last]
    ring
  constructor
  · intro H i hi j hj k hk h1 h2 h3 h4
    have hstr : Straddling X c u v i j k :=
      (straddling_iff c t i j k).mpr ⟨hi, hj, hk, h1, h2, h3, h4⟩
    have hpos := H i j k hstr
    obtain ⟨m, hm, hmeq⟩ := key i hi j hj k hk h1 h2
    rw [hmeq] at hpos
    exact (mul_pos_iff_of_pos_left hm).mp hpos
  · intro H i j k hstr
    obtain ⟨hi, hj, hk, h1, h2, h3, h4⟩ := (straddling_iff c t i j k).mp hstr
    obtain ⟨m, hm, hmeq⟩ := key i hi j hj k hk h1 h2
    rw [hmeq]
    exact mul_pos hm (H i hi j hj k hk h1 h2 h3 h4)

/-- **Sections through a corner, pointwise** (`prop:corner`): for a colouring of points in general position and a
hull edge `uv` whose ends have different colours, a separating plane passes through `p_t`, `0 < t < 1`, iff every
straddling triple satisfies the condition at `t`. -/
theorem corner_plane_iff (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n} (huv : u ≠ v)
    (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ h : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, StrictlySeparates X h c ∧ h (edgePt X u v t) = 0) ↔ CornerCond X c u v t := by
  obtain ⟨g, hg⟩ := cornerHyp_exists hedge
  rw [corner_exists_iff c hc hg ht, cornerCond_iff c hc hg ht]
  exact corner_model (cornerLabels u v) (cornerVec X u v t) (cornerSg c v) (cornerN g) (X v - X u)
    (fun z _ => cornerSg_cases c v z) (cornerHyp_normal hg) (cornerDir_pos hgp huv)
    (fun z hz => cornerHyp_gamma hg t hz) (fun z hz w hw hzw => cornerVec_ne hgp huv t hz hw hzw)

/-- Reals of opposite signs are the values of an affine function at the ends of the edge, and it vanishes at an
interior point. -/
lemma corner_unit_of_opposite {a b : ℝ} (h : a * b < 0) :
    0 < a / (a - b) ∧ a / (a - b) < 1 ∧ (1 - a / (a - b)) * a + a / (a - b) * b = 0 := by
  have hne : a - b ≠ 0 := by
    intro h0
    have : a = b := by linarith
    subst this
    nlinarith [sq_nonneg a]
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · have hb : 0 < b := by nlinarith
      exact div_pos_of_neg_of_neg ha (by linarith)
    · subst ha; simp at h
    · have hb : b < 0 := by nlinarith
      exact div_pos ha (by linarith)
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · have hb : 0 < b := by nlinarith
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · subst ha; simp at h
    · have hb : b < 0 := by nlinarith
      rw [div_lt_one (by linarith)]; linarith
  · field_simp
    ring

/-- **Sections through a corner** (`prop:corner`): the colouring is separable iff the condition holds at some point
of the open edge. -/
theorem corner_separable_iff (X : Config n 3) (hgp : GeneralPosition X) (c : Fin n → Bool) {u v : Fin n}
    (huv : u ≠ v) (hedge : HullFaceIn X Finset.univ {u, v}) (hc : c u ≠ c v) :
    Separable X c ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, CornerCond X c u v t := by
  rw [separable_iff_strictlySeparates]
  constructor
  · rintro ⟨h, hsep⟩
    have hopp : h (X u) * h (X v) < 0 := by
      have hu := hsep u
      have hv := hsep v
      cases hcu : c u <;> cases hcv : c v <;> simp_all <;> nlinarith
    obtain ⟨h1, h2, h3⟩ := corner_unit_of_opposite hopp
    refine ⟨h (X u) / (h (X u) - h (X v)), ⟨h1, h2⟩, ?_⟩
    rw [← corner_plane_iff X hgp c huv hedge hc ⟨h1, h2⟩]
    refine ⟨h, hsep, ?_⟩
    have : ∀ (a b : ℝ), True := fun _ _ => trivial
    rw [aff_edgePt]
    exact h3
  · rintro ⟨t, ht, hcond⟩
    exact (corner_plane_iff X hgp c huv hedge hc ht).mpr hcond |>.imp fun h hh => hh.1

end Laminar
