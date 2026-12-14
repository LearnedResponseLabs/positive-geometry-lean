/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourCounting

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colour_agree_face {T F : Finset (Fin n)} (hT : T.card = 4) (hF : F.card = 3) (hFT : F ⊆ T)
    {c d : Fin n → Bool} (hc : (T.filter fun a => c a = true).card = 2)
    (hd : (T.filter fun a => d a = true).card = 2) (he : ∀ a ∈ F, c a = d a) :
    ∀ a ∈ T, c a = d a := by
  classical
  have hdiff : (T \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFT, hT, hF]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
  have hqm : q ∈ T \ F := hq.symm ▸ Finset.mem_singleton_self q
  have hqF := (Finset.mem_sdiff.mp hqm).2
  have hdecomp : T = insert q F := by
    ext a
    by_cases haF : a ∈ F
    · simp [haF, hFT haF]
    · have hh : a ∈ T \ F ↔ a = q := by rw [hq]; simp
      simpa [haF] using hh
  have hfilter : (F.filter fun a => c a = true) = F.filter fun a => d a = true := by
    apply Finset.filter_congr
    intro a ha
    rw [he a ha]
  have hcq := balanced_forced hqF (hdecomp ▸ hc)
  have hdq := balanced_forced hqF (hdecomp ▸ hd)
  rw [hfilter] at hcq
  intro a ha
  rw [hdecomp] at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hcq.trans hdq.symm
  · exact he a ha

lemma TetStack.colour_determined {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c d : Fin n → Bool} (hc : Balanced K c) (hd : Balanced K d)
    {T : Finset (Fin n)} (hT : T ∈ K) (he : ∀ a ∈ T, c a = d a) : ∀ a ∈ S, c a = d a := by
  induction h generalizing c d T with
  | tile hcard =>
    have hEq := Finset.mem_singleton.mp hT
    subst T
    exact he
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
    have hcK := (balanced_insert_iff.mp hc).1
    have hdK := (balanced_insert_iff.mp hd).1
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hU (hFU hm))
    have heS : ∀ a ∈ S, c a = d a := by
      rcases Finset.mem_insert.mp hT with rfl | hTK
      · exact ih hcK hdK hU (colour_agree_face (h.tile_card U hU) hF hFU (hcK U hU) (hdK U hU)
          (fun a ha => he a (Finset.mem_insert_of_mem ha)))
      · exact ih hcK hdK hTK he
    have hfilter : (F.filter fun a => c a = true) = F.filter fun a => d a = true := by
      apply Finset.filter_congr
      intro a ha
      rw [heS a (h.tile_subset U hU (hFU ha))]
    have hcp := balanced_forced hpF (balanced_insert_iff.mp hc).2
    have hdp := balanced_forced hpF (balanced_insert_iff.mp hd).2
    rw [hfilter] at hcp
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hcp.trans hdp.symm
    · exact heS a ha

def colourRestrictTile (T : Finset (Fin n)) (c : Fin n → Bool) : Fin n → Bool :=
  fun a => if a ∈ T then c a else false

lemma colourRestrictTile_mem {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    {T : Finset (Fin n)} (hT : T ∈ K) {c : Fin n → Bool} (hc : c ∈ colourings S K) :
    colourRestrictTile T c ∈ colourings T {T} := by
  obtain ⟨hc, hs⟩ := mem_colourings.mp hc
  refine mem_colourings.mpr ⟨?_, ?_⟩
  · intro U hU
    have he : U = T := Finset.mem_singleton.mp hU
    subst U
    have hfilter : (T.filter fun a => colourRestrictTile T c a = true) = T.filter fun a => c a = true := by
      apply Finset.filter_congr
      intro a ha
      simp [colourRestrictTile, ha]
    rw [hfilter]
    exact hc T hT
  · intro a ha
    simp [colourRestrictTile, ha]

lemma TetStack.colourRestrictTile_inj {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {T : Finset (Fin n)} (hT : T ∈ K) :
    Set.InjOn (colourRestrictTile T) (colourings S K) := by
  intro c hc d hd he
  obtain ⟨hcK, hcS⟩ := mem_colourings.mp hc
  obtain ⟨hdK, hdS⟩ := mem_colourings.mp hd
  have heT : ∀ a ∈ T, c a = d a := by
    intro a ha
    simpa [colourRestrictTile, ha] using congrFun he a
  have heS := h.colour_determined hcK hdK hT heT
  funext a
  by_cases ha : a ∈ S
  · exact heS a ha
  · rw [hcS a ha, hdS a ha]

lemma TetStack.colourRestrictTile_image {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {T : Finset (Fin n)} (hT : T ∈ K) :
    (colourings S K).image (colourRestrictTile T) = colourings T {T} := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact colourRestrictTile_mem hT hd
  · rw [Finset.card_image_iff.mpr (h.colourRestrictTile_inj hT), h.colourings_card,
      colourings_tile_card, h.tile_card T hT]
    decide

end Laminar
