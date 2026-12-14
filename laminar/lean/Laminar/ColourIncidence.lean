/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourBoundary

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma Thin.mono {K L : Finset (Finset (Fin n))} {c : Fin n → Bool} (hc : Thin L c) (hKL : K ⊆ L) : Thin K c := by
  intro a b hab he
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hKL)).trans (hc a b hab he)

lemma thin_not {K : Finset (Finset (Fin n))} {c : Fin n → Bool} (hc : Thin K c) : Thin K (fun a => !c a) := by
  intro a b hab he
  exact hc a b hab (by simpa using he)

lemma TetStack.face_multiplicity {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {A : Finset (Fin n)} (hA : A.card = 3) : (K.filter fun T => A ⊆ T).card ≤ 2 := by
  classical
  induction h with
  | tile hc => exact (Finset.card_filter_le _ _).trans (by simp)
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, huniq⟩ := hu
    have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    rw [Finset.filter_insert]
    split_ifs with hAnew
    · rw [Finset.card_insert_of_notMem (by simp [hnew])]
      by_cases hpA : p ∈ A
      · have he : (K.filter fun T => A ⊆ T) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro T hT
          obtain ⟨hT, hAT⟩ := Finset.mem_filter.mp hT
          exact hp (h.tile_subset T hT (hAT hpA))
        simp [he]
      · have hAF : A ⊆ F := by
          intro a ha
          exact (Finset.mem_insert.mp (hAnew ha)).resolve_left (fun he => hpA (he ▸ ha))
        have heq : A = F := Finset.eq_of_subset_of_card_le hAF (by omega)
        subst A
        have he : (K.filter fun T => F ⊆ T) = {U} := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun hT => huniq T hT, by rintro rfl; exact ⟨hU, hFU⟩⟩
        simp [he]
    · exact ih

lemma TetStack.neighbour {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hK : 2 ≤ K.card) {T : Finset (Fin n)} (hT : T ∈ K) :
    ∃ U ∈ K, U ≠ T ∧ (T ∩ U).card = 3 := by
  classical
  induction h generalizing T with
  | tile hc => simp at hK
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
    have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    have hpU : p ∉ U := fun hm => hp (h.tile_subset U hU hm)
    have hinter : insert p F ∩ U = F := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | ha, hU⟩
        · exact False.elim (hpU hU)
        · exact ha
      · intro ha
        exact ⟨Or.inr ha, hFU ha⟩
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨U, Finset.mem_insert_of_mem hU, (fun he => hnew (he ▸ hU)), by rw [hinter, hF]⟩
    · by_cases hlarge : 2 ≤ K.card
      · obtain ⟨V, hV, hVT, hTV⟩ := ih hlarge hT
        exact ⟨V, Finset.mem_insert_of_mem hV, hVT, hTV⟩
      · have hone : K.card = 1 := by have := Finset.card_pos.mpr h.nonempty; omega
        obtain ⟨V, hV⟩ := Finset.card_eq_one.mp hone
        have hTU : T = U := by simpa [hV] using (Finset.mem_singleton.mp (hV ▸ hT)).trans (Finset.mem_singleton.mp (hV ▸ hU)).symm
        subst T
        exact ⟨insert p F, Finset.mem_insert_self _ _, fun he => hnew (he.symm ▸ hU), by
          rw [Finset.inter_comm, hinter, hF]⟩

def colourCore (K : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun a => ∀ T ∈ K, a ∈ T

lemma TetStack.core_lower {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : 5 ≤ (colourCore K).card + K.card := by
  classical
  induction h with
  | tile hc => simp [colourCore, hc]
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
    have hcoreU : colourCore K ⊆ U := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2 U hU
    have hpCore : p ∉ colourCore K := fun hm => hp (h.tile_subset U hU (hcoreU hm))
    have he : colourCore (insert (insert p F) K) = colourCore K ∩ F := by
      ext a
      simp only [colourCore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp, Finset.mem_inter]
      constructor
      · rintro ⟨rfl | ha, hrest⟩
        · exact False.elim (hp (h.tile_subset U hU (hrest U hU)))
        · exact ⟨hrest, ha⟩
      · rintro ⟨haK, haF⟩
        exact ⟨Or.inr haF, haK⟩
    have hu_le : (colourCore K ∪ F).card ≤ 4 := by
      simpa [h.tile_card U hU] using Finset.card_le_card (Finset.union_subset hcoreU hFU)
    have hsum := Finset.card_union_add_card_inter (colourCore K) F
    have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    rw [he, Finset.card_insert_of_notMem hnew]
    omega

lemma TetStack.spine_small {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hK : K.card ≤ 3) : ∃ a b, IsSpine K a b := by
  classical
  have hcore := h.core_lower
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (colourCore K).card by omega)
  exact ⟨a, b, ⟨hab, fun T hT => ⟨(Finset.mem_filter.mp ha).2 T hT, (Finset.mem_filter.mp hb).2 T hT⟩⟩⟩

end Laminar
