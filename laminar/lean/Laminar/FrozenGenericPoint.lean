/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenAppend
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_facet_zero_form (X : Config n k) (hgp : GeneralPosition X) (hn : k + 1 ≤ n)
    (T : Finset (Fin n)) (hT : T.card = k) :
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ T, g (X a) = 0) ∧ ∃ q, g (X q) = 1 := by
  have hex : ∃ q : Fin n, q ∉ T := by
    by_contra! hh
    have hs : Finset.univ ⊆ T := fun q _ => hh q
    have hc := Finset.card_le_card hs
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨q,hq⟩ := hex
  obtain ⟨g,hgq,hg⟩ := frozen_simplex_coord X hgp
    (show (insert q T).card = k+1 by rw [Finset.card_insert_of_notMem hq,hT])
    (Finset.mem_insert_self q T)
  exact ⟨g, fun a ha => hg a (Finset.mem_insert_of_mem ha) (by intro he; exact hq (he ▸ ha)), q, hgq⟩

lemma frozen_generic_point (X : Config n k) (hgp : GeneralPosition X) (hn : k + 1 ≤ n)
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, GeneralPosition (frozenAppend X y) := by
  let D := (Finset.univ : Finset (Fin n)).powersetCard k
  let φ : Finset (Fin n) → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun T =>
    if h : T.card = k then Classical.choose (frozen_facet_zero_form X hgp hn T h) else 0
  have hφ : ∀ T ∈ D, (∀ a ∈ T, φ T (X a) = 0) ∧ ∃ q, φ T (X q) = 1 := by
    intro T hT
    have hc := (Finset.mem_powersetCard.mp hT).2
    dsimp [φ]
    rw [dif_pos hc]
    exact Classical.choose_spec (frozen_facet_zero_form X hgp hn T hc)
  obtain ⟨y,hy,hyφ⟩ := frozen_open_avoid_finite hU hne (D.image φ) (by
    intro g hg
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨q,hq⟩ := (hφ T hT).2
    exact ⟨X q, by rw [hq]; norm_num⟩)
  refine ⟨y,hy,frozen_append_gp X hgp y (by omega) ?_⟩
  intro T hT
  have hTD : T ∈ D := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hT⟩
  exact ⟨φ T, (hφ T hTD).1, hyφ (φ T) (Finset.mem_image.mpr ⟨T,hTD,rfl⟩)⟩

lemma frozen_add_cap_point (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    (hn : k + 1 ≤ n) {F : Finset (Fin n)} (hF : SupportingIn X Finset.univ F) :
    ∃ y : Fin k → ℝ, GeneralPosition (frozenAppend X y) ∧
      BeyondOnly (frozenAppend X y) (Finset.univ.map Fin.castSuccEmb)
        (F.map Fin.castSuccEmb) (Fin.last n) := by
  obtain ⟨U,hU,hne,hb⟩ := frozen_beyond_open X hk hgp (by simpa) hF
  obtain ⟨y,hy,hgp'⟩ := frozen_generic_point X hgp hn hU hne
  have heq : (fun i => frozenAppend X y (Fin.castSuccEmb i)) = X := by funext i; simp
  refine ⟨y,hgp',?_,?_,?_⟩
  · apply (frozen_map_supporting (frozenAppend X y) Fin.castSuccEmb Finset.univ F).mpr
    rwa [heq]
  · intro g hg hpos
    rw [frozen_append_last]
    exact (hb y hy).1 g (by simpa using hg) (by simpa using hpos)
  · intro G hG hne g hg hpos
    have hsub := hG.1
    let H := frozenPull Fin.castSuccEmb G
    have hmap : H.map Fin.castSuccEmb = G := frozen_map_pull _ hsub
    have hH : SupportingIn X Finset.univ H := by
      have hh := (frozen_map_supporting (frozenAppend X y) Fin.castSuccEmb Finset.univ H).mp (hmap.symm ▸ hG)
      simpa only [heq] using hh
    have hne' : H ≠ F := by intro he; exact hne (he ▸ hmap.symm)
    rw [frozen_append_last]
    apply (hb y hy).2 H hH hne' g
    · rw [← hmap] at hg
      simpa using hg
    · rw [← hmap] at hpos
      simpa using hpos

end Laminar
