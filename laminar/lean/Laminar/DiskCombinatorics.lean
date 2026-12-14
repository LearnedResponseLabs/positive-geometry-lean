/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskDefs
import Laminar.ColourBoundary

noncomputable section
namespace Laminar
variable {n : ℕ}

theorem tetStack_card {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) : K.card = n - 3 := by
  have hc := h.card
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma disk_boundary_iff {K : Finset (Finset (Fin n))} {F : Finset (Fin n)} :
    F ∈ boundaryFaces K ↔ F ∈ colourBoundary K := mem_colourBoundary.symm

lemma TetStack.disk_edge_boundary {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {T : Finset (Fin n)} (hT : T ∈ K) {a b : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ F ∈ colourBoundary K, a ∈ F ∧ b ∈ F := by
  classical
  induction h with
  | @tile T hc =>
    have he := Finset.mem_singleton.mp hT
    subst_vars
    obtain ⟨F, hsub, hFT, hFc⟩ := Finset.exists_subsuperset_card_eq
      (show ({a, b} : Finset (Fin n)) ⊆ T by simp [Finset.insert_subset_iff, ha, hb])
      (show ({a, b} : Finset (Fin n)).card ≤ 3 by simp [Finset.card_pair hab])
      (show 3 ≤ T.card by omega)
    refine ⟨F, mem_colourBoundary.mpr ⟨hFc, T, ⟨by simp, hFT⟩, ?_⟩,
      hsub (by simp), hsub (by simp)⟩
    intro U hU
    simpa using hU.1
  | @stack S F K p h hp hFc hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
    have hpF : p ∉ F := fun hm => hp (h.tile_subset U hUK (hFU hm))
    have new_face (G : Finset (Fin n)) (hpG : p ∈ G) (hG : G ⊆ insert p F) (hc : G.card = 3) :
        G ∈ colourBoundary (insert (insert p F) K) := by
      rw [colourBoundary_stack h hp hFc ⟨U, ⟨hUK, hFU⟩, huniq⟩]
      exact Finset.mem_union_right _ ((colourNewFaces_spec hpF).mpr ⟨hpG, hG, hc⟩)
    rcases Finset.mem_insert.mp hT with he | hT
    · subst T
      obtain ⟨G, hsub, hGF, hGc⟩ := Finset.exists_subsuperset_card_eq
        (show insert p ({a, b} : Finset (Fin n)) ⊆ insert p F by simp [Finset.insert_subset_iff, ha, hb])
        (show (insert p ({a, b} : Finset (Fin n))).card ≤ 3 by
          calc _ ≤ ({a, b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
               _ = 3 := by simp [Finset.card_pair hab])
        (show 3 ≤ (insert p F).card by simp [Finset.card_insert_of_notMem hpF, hFc])
      exact ⟨G, new_face G (hsub (by simp)) hGF hGc,
        hsub (by simp), hsub (by simp)⟩
    · obtain ⟨G, hG, haG, hbG⟩ := ih hT
      by_cases he : G = F
      · subst G
        refine ⟨insert p {a, b}, new_face _ (by simp) ?_ ?_, by simp, by simp⟩
        · simp [Finset.insert_subset_iff, haG, hbG]
        · rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact fun hh => hpF (hh.elim (fun he => he ▸ haG) (fun he => he ▸ hbG))
      · refine ⟨G, ?_, haG, hbG⟩
        rw [colourBoundary_stack h hp hFc ⟨U, ⟨hUK, hFU⟩, huniq⟩]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hG⟩)

theorem tile_edge_boundary {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {T : Finset (Fin n)}
    (hT : T ∈ K) {a b : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ F ∈ boundaryFaces K, a ∈ F ∧ b ∈ F := by
  obtain ⟨F, hF, hmem⟩ := h.disk_edge_boundary hT ha hb hab
  exact ⟨F, disk_boundary_iff.mpr hF, hmem⟩

theorem boundaryFace_mixed_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) {c : Fin n → Bool}
    (hc : Balanced K c) {F : Finset (Fin n)} (hF : F ∈ boundaryFaces K) :
    {e | e ∈ mixedEdges K c ∧ e ⊆ F}.ncard = 2 := by
  classical
  obtain ⟨hFc, T, ⟨hTK, hFT⟩, _⟩ := hF
  have hbound (col : Bool) : (F.filter fun a => c a = col).card ≤ 2 := by
    calc _ ≤ (T.filter fun a => c a = col).card :=
           Finset.card_le_card (Finset.filter_subset_filter _ hFT)
         _ = 2 := hc.filter_card h col hTK
  have he : {e | e ∈ mixedEdges K c ∧ e ⊆ F} =
      ↑(F.powerset.filter fun e => e.card = 2 ∧ ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) := by
    ext e
    simp only [mixedEdges, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact fun ⟨⟨hec, _, hm⟩, heF⟩ => ⟨heF, hec, hm⟩
    · exact fun ⟨heF, hec, hm⟩ => ⟨⟨hec, ⟨T, hTK, heF.trans hFT⟩, hm⟩, heF⟩
  rw [he, Set.ncard_coe_finset]
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hFc
  have hs : ({d} : Finset (Fin n)).powerset = {∅, {d}} := by
    ext e
    simp [Finset.subset_singleton_iff]
  have ht := hbound true
  have hf := hbound false
  cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;>
    simp [Finset.powerset_insert, hs, Finset.filter_insert, Finset.filter_singleton, hca, hcb, hcd,
      hab, had, hbd] at ht hf ⊢
  all_goals
    apply Finset.card_pair
    intro heq
    have hm1 := Finset.ext_iff.mp heq a
    have hm2 := Finset.ext_iff.mp heq b
    simp [hab, had, hbd, Ne.symm hab] at hm1 hm2

end Laminar
