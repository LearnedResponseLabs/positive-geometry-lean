/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeBasic

noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma realize_open_line_small {U : Set (Fin k → ℝ)} (hU : IsOpen U) {x : Fin k → ℝ}
    (hx : x ∈ U) (y : Fin k → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t) • x + t • y ∈ U := by
  have hc : Continuous (fun t : ℝ => (1-t) • x + t • y) := by fun_prop
  have ho := hU.preimage hc
  have hz : (0 : ℝ) ∈ (fun t : ℝ => (1-t) • x + t • y) ⁻¹' U := by simpa using hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t : ℝ := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨t, ht, ht1, hb ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htε

/-- The beyond-only region meets every open neighbourhood of a vertex of the facet.
Adapted from `frozen_beyond_open`, preserving its positive-multiple convention. -/
lemma realize_beyond_open_meets (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} (hC : k + 1 ≤ S.card) (hF : SupportingIn X S F)
    {O : Set (Fin k → ℝ)} (hO : IsOpen O) {a : Fin n} (ha : a ∈ F) (haO : X a ∈ O) :
    ∃ U : Set (Fin k → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, y ∈ O ∧
      (∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ F, g (X a) = 0) →
        (∀ c ∈ S, c ∉ F → 0 < g (X c)) → g y < 0) ∧
      ∀ G : Finset (Fin n), SupportingIn X S G → G ≠ F →
        ∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ G, g (X a) = 0) →
          (∀ c ∈ S, c ∉ G → 0 < g (X c)) → 0 < g y := by
  let φ : Finset (Fin n) → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun G =>
    if h : SupportingIn X S G then Classical.choose h.2.2 else 0
  have hφ : ∀ G, SupportingIn X S G →
      (∀ a ∈ G, φ G (X a) = 0) ∧ (∀ a ∈ S, a ∉ G → 0 < φ G (X a)) := by
    intro G hG
    dsimp [φ]
    rw [dif_pos hG]
    exact Classical.choose_spec hG.2.2
  let facets := Finset.univ.filter fun G : Finset (Fin n) => SupportingIn X S G ∧ G ≠ F
  let V : Set (Fin k → ℝ) := {y | ∀ G ∈ facets, 0 < φ G y}
  have hV : IsOpen V := by
    simpa only [V, Set.setOf_forall] using
      (isOpen_biInter_finset fun G (_ : G ∈ facets) => isOpen_lt continuous_const (φ G).continuous_of_finiteDimensional)
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (X '' (F : Set (Fin n))))
    ⟨X a, subset_convexHull ℝ _ (Set.mem_image_of_mem X ha)⟩
  have hz₀V : z₀ ∈ V := by
    intro G hG
    obtain ⟨hGS, hne⟩ := (Finset.mem_filter.mp hG).2
    have hex : ∃ b ∈ F, b ∉ G := by
      by_contra! hn
      exact hne (Finset.eq_of_subset_of_card_le hn (by rw [hF.2.1, hGS.2.1])).symm
    obtain ⟨b, hb, hnb⟩ := hex
    apply affine_pos_on_intrinsicInterior (φ G) ?_
      (subset_convexHull ℝ _ (Set.mem_image_of_mem X hb)) ((hφ G hGS).2 b (hF.1 hb) hnb) hz₀
    intro y hy
    apply frozen_hull_nonneg X F (φ G) ?_ y hy
    intro c hc
    by_cases hcG : c ∈ G
    · exact ((hφ G hGS).1 c hcG).ge
    · exact ((hφ G hGS).2 c (hF.1 hc) hcG).le
  have hφz₀ : φ F z₀ = 0 := hull_form_zero X F (φ F) (hφ F hF).1 z₀ (intrinsicInterior_subset hz₀)
  obtain ⟨t, ht, ht1, htO⟩ := realize_open_line_small hO haO z₀
  let z := (1-t) • X a + t • z₀
  have hzV : z ∈ V := by
    intro G hG
    have hGS := (Finset.mem_filter.mp hG).2.1
    have hnonneg : 0 ≤ φ G (X a) := by
      by_cases haG : a ∈ G
      · exact ((hφ G hGS).1 a haG).ge
      · exact ((hφ G hGS).2 a (hF.1 ha) haG).le
    dsimp [z]
    rw [frozen_affine_line]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hnonneg) (mul_pos ht (hz₀V G hG))
  have hφz : φ F z = 0 := by
    dsimp [z]
    rw [frozen_affine_line, (hφ F hF).1 a ha, hφz₀]
    ring
  obtain ⟨q, hq, hnq⟩ := supporting_extra_label X hC hF
  let w := (1 - (-1 : ℝ)) • z + (-1 : ℝ) • X q
  have hw : φ F w < 0 := by
    dsimp [w]
    rw [frozen_affine_line, hφz]
    have hh := (hφ F hF).2 q hq hnq
    linarith
  obtain ⟨u, hu, huV⟩ := frozen_open_line (hV.inter hO) ⟨hzV, htO⟩ w
  have huneg : φ F ((1-u) • z + u • w) < 0 := by
    rw [frozen_affine_line, hφz, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hu hw
  refine ⟨(V ∩ O) ∩ {y | φ F y < 0},
    (hV.inter hO).inter (isOpen_lt (φ F).continuous_of_finiteDimensional continuous_const),
    ⟨(1-u) • z + u • w, huV, huneg⟩, ?_⟩
  intro y hy
  refine ⟨hy.1.2, ?_, ?_⟩
  · intro g hg hgp'
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hF g (φ F) hg (hφ F hF).1 hgp' (hφ F hF).2
    rw [he]
    change r * φ F y < 0
    exact mul_neg_of_pos_of_neg hr hy.2
  · intro G hG hne g hg hgp'
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hG g (φ G) hg (hφ G hG).1 hgp' (hφ G hG).2
    rw [he]
    change 0 < r * φ G y
    exact mul_pos hr (hy.1.1 G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hne⟩))

end Laminar
