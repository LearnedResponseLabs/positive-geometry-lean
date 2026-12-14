/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourIncidence
import Laminar.ColourExtend

noncomputable section
namespace Laminar
variable {n : ℕ}

def ColourApart (K : Finset (Finset (Fin n))) (c d : Fin n → Bool) : Prop :=
  ∀ a b, a ≠ b → (∃ T ∈ K, a ∈ T ∧ b ∈ T) → c a = c b → d a ≠ d b

lemma Thin.spine_mixed {K : Finset (Finset (Fin n))} {c : Fin n → Bool} (ht : Thin K c)
    (hK : 3 ≤ K.card) {a b : Fin n} (hs : IsSpine K a b) : c a ≠ c b := by
  classical
  intro he
  have hb := ht a b hs.1 he
  have hfilter : (K.filter fun T => a ∈ T ∧ b ∈ T) = K := Finset.filter_eq_self.mpr hs.2
  rw [hfilter] at hb
  omega

lemma Thin.new_face_pair {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p a b : Fin n}
    (h : TetStack S K) (hp : p ∉ S) {c : Fin n → Bool} (ht : Thin (insert (insert p F) K) c)
    (hab : a ≠ b) (ha : a ∈ F) (hb : b ∈ F)
    {U V : Finset (Fin n)} (hU : U ∈ K) (hV : V ∈ K) (hUV : U ≠ V)
    (haU : a ∈ U) (hbU : b ∈ U) (haV : a ∈ V) (hbV : b ∈ V) : c a ≠ c b := by
  classical
  intro he
  have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
  have hnU : insert p F ≠ U := fun he => hnew (he.symm ▸ hU)
  have hnV : insert p F ≠ V := fun he => hnew (he.symm ▸ hV)
  have hsub : {insert p F, U, V} ⊆ ((insert (insert p F) K).filter fun T => a ∈ T ∧ b ∈ T) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
    exact ⟨⟨by simp, by simp [ha], by simp [hb]⟩,
      ⟨by simp [hU], haU, hbU⟩, ⟨by simp [hV], haV, hbV⟩⟩
  have hlo := Finset.card_le_card hsub
  simp [hnU, hnV, hUV] at hlo
  have hhi := ht a b hab he
  omega

lemma twoThin_preserve_spine {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hFK : ∃ U ∈ K, F ⊆ U)
    (hK : 3 ≤ K.card) {c d : Fin n → Bool}
    (htc : Thin (insert (insert p F) K) c) (htd : Thin (insert (insert p F) K) d)
    (hap : ColourApart K c d) {a b : Fin n} (hs : IsSpine K a b) : a ∈ F ∧ b ∈ F := by
  classical
  have tc := htc.mono (Finset.subset_insert _ _)
  have td := htd.mono (Finset.subset_insert _ _)
  have hcab := tc.spine_mixed hK hs
  have hdab := td.spine_mixed hK hs
  obtain ⟨U, hU, hFU⟩ := hFK
  obtain ⟨V, hV, hVU, hface⟩ := h.neighbour (by omega) hU
  have hU4 := h.tile_card U hU
  have hsub : F ∪ (U ∩ V) ⊆ U := Finset.union_subset hFU Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter F (U ∩ V)
  have hi : 2 ≤ (F ∩ (U ∩ V)).card := by omega
  have one (a b : Fin n) (hs : IsSpine K a b) (hca : c a ≠ c b) (hda : d a ≠ d b) : a ∈ F := by
    by_contra haF
    have hFa : F = U.erase a := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.mpr ⟨fun he => haF (he ▸ hx), hFU hx⟩) (by
        rw [Finset.card_erase_of_mem (hs.2 U hU).1, hU4, hF])
    have hbF : b ∈ F := by rw [hFa]; exact Finset.mem_erase.mpr ⟨hs.1.symm, (hs.2 U hU).2⟩
    obtain ⟨x, hx, hxb⟩ : ∃ x ∈ F ∩ (U ∩ V), x ≠ b := by
      by_contra! hn
      have hsub : F ∩ (U ∩ V) ⊆ {b} := by intro x hx; simpa using hn x hx
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    obtain ⟨hxF, hxUV⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxU, hxV⟩ := Finset.mem_inter.mp hxUV
    have hbxC := htc.new_face_pair h hp hxb.symm hbF hxF hU hV hVU.symm
      (hs.2 U hU).2 hxU (hs.2 V hV).2 hxV
    have hbxD := htd.new_face_pair h hp hxb.symm hbF hxF hU hV hVU.symm
      (hs.2 U hU).2 hxU (hs.2 V hV).2 hxV
    have hax : a ≠ x := fun he => haF (he.symm ▸ hxF)
    have hcax : c a = c x := (by decide : ∀ u v w : Bool, u ≠ v → v ≠ w → u = w) _ _ _ hca hbxC
    have hdax : d a = d x := (by decide : ∀ u v w : Bool, u ≠ v → v ≠ w → u = w) _ _ _ hda hbxD
    exact hap a x hax ⟨U, hU, (hs.2 U hU).1, hxU⟩ hcax hdax
  exact ⟨one a b hs hcab hdab, one b a ⟨hs.1.symm, fun T hT => (hs.2 T hT).symm⟩ hcab.symm hdab.symm⟩

lemma TetStack.two_thin_spine {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c d : Fin n → Bool} (hc : Balanced K c) (hd : Balanced K d)
    (htc : Thin K c) (htd : Thin K d) (hap : ColourApart K c d) : ∃ a b, IsSpine K a b := by
  classical
  induction h with
  | tile hT => exact (TetStack.tile hT).spine_small (by simp)
  | @stack S F K p h hp hF hu ih =>
    have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    have hstack := TetStack.stack h hp hF hu
    by_cases hsmall : K.card ≤ 2
    · exact hstack.spine_small (by rw [Finset.card_insert_of_notMem hnew]; omega)
    have hcK := (balanced_insert_iff.mp hc).1
    have hdK := (balanced_insert_iff.mp hd).1
    have htKc := htc.mono (Finset.subset_insert _ _)
    have htKd := htd.mono (Finset.subset_insert _ _)
    have hapK : ColourApart K c d := by
      rintro a b hab ⟨U, hU, ha, hb⟩ he
      exact hap a b hab ⟨U, Finset.mem_insert_of_mem hU, ha, hb⟩ he
    obtain ⟨a, b, hs⟩ := ih hcK hdK htKc htKd hapK
    obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
    obtain ⟨haF, hbF⟩ := twoThin_preserve_spine h hp hF ⟨U, hU, hFU⟩ (by omega) htc htd hapK hs
    refine ⟨a, b, ⟨hs.1, ?_⟩⟩
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨by simp [haF], by simp [hbF]⟩
    · exact hs.2 T hT

end Laminar
