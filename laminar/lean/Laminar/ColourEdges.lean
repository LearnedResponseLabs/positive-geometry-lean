/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourRestriction

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colourings_tile_edge_card {T : Finset (Fin n)} (hT : T.card = 4) {a b : Fin n}
    (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    ((colourings T {T}).filter fun c => c a = c b).card = 2 := by
  classical
  let ca : Fin n → Bool := fun x => decide (x = a ∨ x = b)
  let cb := colourRestrictTile T fun x => !ca x
  have hstack : TetStack T {T} := TetStack.tile hT
  have hsp : IsSpine {T} a b := ⟨hab, by simpa using And.intro ha hb⟩
  have hca : ca ∈ colourings T {T} := mem_colourings.mpr ⟨spine_balanced hstack hsp, by
    intro x hx
    have hxa : x ≠ a := fun he => hx (he.symm ▸ ha)
    have hxb : x ≠ b := fun he => hx (he.symm ▸ hb)
    simp [ca, hxa, hxb]⟩
  have hcb : cb ∈ colourings T {T} := by
    apply colourRestrictTile_mem (S := Finset.univ) (K := {T}) (Finset.mem_singleton_self T)
    exact mem_colourings.mpr ⟨balanced_not hstack (mem_colourings.mp hca).1, by simp⟩
  have hcab : ca a = ca b := by simp [ca]
  have hcbb : cb a = cb b := by simp [cb, colourRestrictTile, ca, ha, hb]
  have hne : ca ≠ cb := by
    intro he
    have := congrFun he a
    simp [ca, cb, colourRestrictTile, ha] at this
  have he : (colourings T {T}).filter (fun c => c a = c b) = {ca, cb} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, heq⟩
      obtain ⟨hcK, hcS⟩ := mem_colourings.mp hc
      have hpair : ({a,b} : Finset (Fin n)) ⊆ T.filter fun x => c x = c a := by
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, ha, hb, heq]
      have hfilter : (T.filter fun x => c x = c a) = {a,b} := by
        symm
        apply Finset.eq_of_subset_of_card_le hpair
        rw [Finset.card_pair hab, hcK.filter_card hstack (c a) (Finset.mem_singleton_self T)]
      have hrel (x : Fin n) (hx : x ∈ T) : c x = c a ↔ x = a ∨ x = b := by
        have hh := Finset.ext_iff.mp hfilter x
        simpa [hx] using hh
      cases hv : c a with
      | false =>
        right
        funext x
        by_cases hx : x ∈ T
        · have hh := hrel x hx
          simp only [hv] at hh
          change c x = (if x ∈ T then !ca x else false)
          rw [if_pos hx]
          change c x = !decide (x = a ∨ x = b)
          simp only [← hh]
          cases c x <;> rfl
        · simp [cb, colourRestrictTile, hx, hcS x hx]
      | true =>
        left
        funext x
        by_cases hx : x ∈ T
        · have hh := hrel x hx
          simp only [hv] at hh
          change c x = decide (x = a ∨ x = b)
          simp only [← hh]
          cases c x <;> rfl
        · have hxa : x ≠ a := fun he => hx (he.symm ▸ ha)
          have hxb : x ≠ b := fun he => hx (he.symm ▸ hb)
          simp [ca, hcS x hx, hxa, hxb]
    · rintro (rfl | rfl)
      · exact ⟨hca, hcab⟩
      · exact ⟨hcb, hcbb⟩
  rw [he, Finset.card_pair hne]

lemma TetStack.colourings_edge_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {a b : Fin n} (hab : a ≠ b) (he : ∃ T ∈ K, a ∈ T ∧ b ∈ T) :
    ((colourings S K).filter fun c => c a = c b).card = 2 := by
  classical
  obtain ⟨T, hT, ha, hb⟩ := he
  rw [← colourings_tile_edge_card (h.tile_card T hT) hab ha hb]
  apply Finset.card_bij (fun c _ => colourRestrictTile T c)
  · intro c hc
    obtain ⟨hc, heq⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨colourRestrictTile_mem hT hc, by simpa [colourRestrictTile, ha, hb] using heq⟩
  · intro c hc d hd heq
    exact h.colourRestrictTile_inj hT (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 heq
  · intro c hc
    obtain ⟨hc, heq⟩ := Finset.mem_filter.mp hc
    rw [← h.colourRestrictTile_image hT] at hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, by simpa [colourRestrictTile, ha, hb] using heq⟩, rfl⟩

theorem edge_mono_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {a b : Fin n} (hab : a ≠ b)
    (he : ∃ T ∈ K, a ∈ T ∧ b ∈ T) : {c : Fin n → Bool | Balanced K c ∧ c a = c b}.ncard = 2 := by
  classical
  have heq : {c : Fin n → Bool | Balanced K c ∧ c a = c b} =
      ↑((colourings Finset.univ K).filter fun c => c a = c b) := by
    ext c
    simp
  rw [heq, Set.ncard_coe_finset, h.colourings_edge_card hab he]

end Laminar
