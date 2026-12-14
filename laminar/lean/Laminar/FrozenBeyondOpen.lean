/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenOpen
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_positive_multiple (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} (hC : k + 1 ≤ S.card) (hF : SupportingIn X S F)
    (f g : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hf : ∀ a ∈ F, f (X a) = 0) (hg : ∀ a ∈ F, g (X a) = 0)
    (hfp : ∀ a ∈ S, a ∉ F → 0 < f (X a))
    (hgp' : ∀ a ∈ S, a ∉ F → 0 < g (X a)) : ∃ r : ℝ, 0 < r ∧ f = r • g := by
  obtain ⟨a, ha, hna⟩ := supporting_extra_label X hC hF
  obtain ⟨r, hr⟩ := form_multiple_on X hgp hF.2.1 f g hf hg (hgp' a ha hna).ne'
  refine ⟨r, ?_, hr⟩
  have hp := hfp a ha hna
  rw [hr] at hp
  change 0 < r * g (X a) at hp
  exact (mul_pos_iff_of_pos_right (hgp' a ha hna)).mp hp

lemma frozen_beyond_open (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} (hC : k + 1 ≤ S.card) (hF : SupportingIn X S F) :
    ∃ U : Set (Fin k → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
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
  let U : Set (Fin k → ℝ) := {y | ∀ G ∈ facets, 0 < φ G y}
  have hU : IsOpen U := by
    simpa only [U, Set.setOf_forall] using
      (isOpen_biInter_finset fun G (_ : G ∈ facets) => isOpen_lt continuous_const (φ G).continuous_of_finiteDimensional)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by rw [hF.2.1]; omega)
  obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (X '' (F : Set (Fin n))))
    ⟨X a, subset_convexHull ℝ _ (Set.mem_image_of_mem X ha)⟩
  have hzU : z ∈ U := by
    intro G hG
    obtain ⟨hGS, hne⟩ := (Finset.mem_filter.mp hG).2
    have hex : ∃ b ∈ F, b ∉ G := by
      by_contra! hn
      exact hne (Finset.eq_of_subset_of_card_le hn (by rw [hF.2.1, hGS.2.1])).symm
    obtain ⟨b, hb, hnb⟩ := hex
    apply affine_pos_on_intrinsicInterior (φ G) ?_
      (subset_convexHull ℝ _ (Set.mem_image_of_mem X hb)) ((hφ G hGS).2 b (hF.1 hb) hnb) hz
    intro y hy
    apply frozen_hull_nonneg X F (φ G) ?_ y hy
    intro c hc
    by_cases hcG : c ∈ G
    · exact ((hφ G hGS).1 c hcG).ge
    · exact ((hφ G hGS).2 c (hF.1 hc) hcG).le
  have hφz : φ F z = 0 := hull_form_zero X F (φ F) (hφ F hF).1 z (intrinsicInterior_subset hz)
  obtain ⟨q, hq, hnq⟩ := supporting_extra_label X hC hF
  let w := (1 - (-1 : ℝ)) • z + (-1 : ℝ) • X q
  have hw : φ F w < 0 := by
    dsimp [w]
    rw [frozen_affine_line, hφz]
    have hh := (hφ F hF).2 q hq hnq
    linarith
  obtain ⟨t, ht, htu⟩ := frozen_open_line hU hzU w
  have htneg : φ F ((1-t) • z + t • w) < 0 := by
    rw [frozen_affine_line, hφz, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg ht hw
  refine ⟨U ∩ {y | φ F y < 0}, hU.inter (isOpen_lt (φ F).continuous_of_finiteDimensional continuous_const),
    ⟨(1-t) • z + t • w, htu, htneg⟩, ?_⟩
  intro y hy
  constructor
  · intro g hg hgp'
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hF g (φ F) hg (hφ F hF).1 hgp' (hφ F hF).2
    rw [he]
    change r * φ F y < 0
    exact mul_neg_of_pos_of_neg hr hy.2
  · intro G hG hne g hg hgp'
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hG g (φ G) hg (hφ G hG).1 hgp' (hφ G hG).2
    rw [he]
    change 0 < r * φ G y
    exact mul_pos hr (hy.1 G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hne⟩))

end Laminar
