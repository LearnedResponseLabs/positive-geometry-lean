/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs
import Laminar.RealizeOpen
import Laminar.RealizeExtend

noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

/-- A prescribed open region meeting the hull of a facet also
meets the beyond-only region. This is the interior-point version of
`realize_beyond_open_meets`, needed for two simultaneous affine inequalities. -/
lemma coexist_beyond_open_hull (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} (hC : k + 1 ≤ S.card) (hF : SupportingIn X S F)
    {O : Set (Fin k → ℝ)} (hO : IsOpen O) {x : Fin k → ℝ}
    (hx : x ∈ convexHull ℝ (X '' (F : Set (Fin n)))) (hxO : x ∈ O) :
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
      (isOpen_biInter_finset fun G (_ : G ∈ facets) =>
        isOpen_lt continuous_const (φ G).continuous_of_finiteDimensional)
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior
    (convex_convexHull ℝ (X '' (F : Set (Fin n)))) ⟨x, hx⟩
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
  obtain ⟨t, ht, ht1, htO⟩ := realize_open_line_small hO hxO z₀
  let z := (1-t) • x + t • z₀
  have hzV : z ∈ V := by
    intro G hG
    have hGS := (Finset.mem_filter.mp hG).2.1
    have hnonneg : 0 ≤ φ G x := by
      apply frozen_hull_nonneg X F (φ G) ?_ x hx
      intro a ha
      by_cases haG : a ∈ G
      · exact ((hφ G hGS).1 a haG).ge
      · exact ((hφ G hGS).2 a (hF.1 ha) haG).le
    dsimp [z]
    rw [frozen_affine_line]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hnonneg)
      (mul_pos ht (hz₀V G hG))
  have hφx : φ F x = 0 := hull_form_zero X F (φ F) (hφ F hF).1 x hx
  have hφz₀ : φ F z₀ = 0 :=
    hull_form_zero X F (φ F) (hφ F hF).1 z₀ (intrinsicInterior_subset hz₀)
  have hφz : φ F z = 0 := by
    dsimp [z]
    rw [frozen_affine_line, hφx, hφz₀]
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
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hF g (φ F)
      hg (hφ F hF).1 hgp' (hφ F hF).2
    rw [he]
    change r * φ F y < 0
    exact mul_neg_of_pos_of_neg hr hy.2
  · intro G hG hne g hg hgp'
    obtain ⟨r, hr, he⟩ := frozen_positive_multiple X hgp hC hG g (φ G)
      hg (hφ G hG).1 hgp' (hφ G hG).2
    rw [he]
    change 0 < r * φ G y
    exact mul_pos hr (hy.1.1 G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hne⟩))

/-- Stack one new label in any open set meeting the facet,
keeping all earlier labels and general position. -/
lemma coexist_extend_in_open {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hgp : GeneralPosition X) (hstack : Stacking X S K)
    {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
    (hmeet : ∃ z ∈ convexHull ℝ (X '' (F : Set (Fin n))), z ∈ O) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y (insert p S) (insert (insert p F) K) ∧
      (∀ i ∈ S, X i = Y i) ∧ Y p ∈ O := by
  have hFS : F ⊆ S := by
    obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
    exact hFT.trans (h.tile_subset T hT)
  have hfacet := (stacking_facets X hgp hstack F).mpr ⟨hF, hu⟩
  obtain ⟨z, hz, hzO⟩ := hmeet
  obtain ⟨U, hU, hne, hb⟩ := coexist_beyond_open_hull X hgp h.card_lower hfacet hO hz hzO
  have hn : 3 + 1 ≤ n := by
    have hcard := Finset.card_le_univ S
    have hl := h.card_lower
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨y, hy, hnew⟩ := realize_generic_update X hgp hn p hU hne
  let Y := Function.update X p y
  have he : ∀ i ∈ S, X i = Y i := by
    intro i hi
    exact (Function.update_of_ne (show i ≠ p from fun e => hp (e ▸ hi)) y X).symm
  refine ⟨Y, hnew, Stacking.stack (realize_stacking_congr hstack he) hp ?_, he, ?_⟩
  · refine ⟨realize_supporting_congr he hfacet, ?_, ?_⟩
    · intro f hz hpos
      change f (Function.update X p y p) < 0
      rw [Function.update_self]
      exact (hb y hy).2.1 f (fun a ha => by rw [he a (hFS ha)]; exact hz a ha)
        (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
    · intro G hG hn f hz hpos
      change 0 < f (Function.update X p y p)
      rw [Function.update_self]
      exact (hb y hy).2.2 G (realize_supporting_congr (fun a ha => (he a ha).symm) hG) hn f
        (fun a ha => by rw [he a (hG.1 ha)]; exact hz a ha)
        (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
  · simpa only [Y, Function.update_self] using (hb y hy).1

end Laminar
