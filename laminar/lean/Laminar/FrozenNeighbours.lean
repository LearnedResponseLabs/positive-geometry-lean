/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenFill
import Laminar.StackLeaf
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_cells_injective (X : Config n k) {V T U : Finset (Fin n)} (hT : T ⊆ V) (hU : U ⊆ V)
    (he : T ∪ interiorPts X V T = U ∪ interiorPts X V U) : T = U := by
  have hsub {A B : Finset (Fin n)} (hA : A ⊆ V)
      (h : A ∪ interiorPts X V A = B ∪ interiorPts X V B) : A ⊆ B := by
    intro a ha
    have hh : a ∈ B ∪ interiorPts X V B := h ▸ Finset.mem_union_left _ ha
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hh
    · exact ((Finset.mem_filter.mp hh).2.1 (hA ha)).elim
  exact Finset.Subset.antisymm (hsub hT he) (hsub hU he.symm)

lemma frozen_stacked_triple (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {F A B D : Finset (Fin n)} (hs : SeparatingIn X Finset.univ F)
    (hA : A ∈ K) (hB : B ∈ K) (hD : D ∈ K) (hne : A ≠ B)
    (hFA : F ⊆ A) (hFB : F ⊆ B) (hFD : F ⊆ D) : D = A ∨ D = B := by
  let node (T : Finset (Fin n)) (hT : T ∈ K) : PieceNode X :=
    ⟨T ∪ interiorPts X V T, (stacked_interior_pieces X hk hgp hK hV _).mpr ⟨T, hT, rfl⟩⟩
  have hinj {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (he : node A hA = node B hB) : A = B :=
    frozen_cells_injective X (stacking_tile_subset X hK A hA) (stacking_tile_subset X hK B hB)
      (congrArg Subtype.val he)
  rcases separator_piece_triple X hk hgp hs (node A hA) (node B hB) (node D hD)
    (fun he => hne (hinj hA hB he)) (hFA.trans Finset.subset_union_left)
    (hFB.trans Finset.subset_union_left) (hFD.trans Finset.subset_union_left) with he | he
  · exact Or.inl (hinj hD hA he)
  · exact Or.inr (hinj hD hB he)

lemma frozen_inter_card_le {T U : Finset (Fin n)} (hT : T.card = k + 1) (hU : U.card = k + 1)
    (hne : U ≠ T) : (U ∩ T).card ≤ k := by
  have hc := Finset.card_le_card (Finset.inter_subset_left : U ∩ T ⊆ U)
  by_contra hn
  have heU : U ∩ T = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have heT : U ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (heU.symm.trans heT)

lemma frozen_shared_inter {T U F : Finset (Fin n)} (hT : T.card = k + 1) (hU : U.card = k + 1)
    (hne : U ≠ T) (hFc : F.card = k) (hFT : F ⊆ T) (hFU : F ⊆ U) : F = U ∩ T := by
  exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hFU hFT)
    (by rw [hFc]; exact frozen_inter_card_le hT hU hne)

lemma frozen_neighbour_card (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T : Finset (Fin n)} (hT : T ∈ K) {inh : Finset (Finset (Fin n))} (hp : Piece X (T ∪ interiorPts X V T) inh) :
    (K.filter fun U => U ≠ T ∧ (U ∩ T).card = k).card = inh.card := by
  let N := K.filter fun U => U ≠ T ∧ (U ∩ T).card = k
  have hi := stacked_interior_piece_inh X hk hgp hK hV hT hp
  have hsep {U : Finset (Fin n)} (hU : U ∈ N) : SeparatingIn X Finset.univ (U ∩ T) := by
    obtain ⟨hUK, hne, hc⟩ := Finset.mem_filter.mp hU
    exact (stacked_interior_separators X hk hgp hK hV _).mpr
      ⟨hc, U, hUK, T, hT, hne, Finset.inter_subset_left, Finset.inter_subset_right⟩
  have himage : N.image (fun U => U ∩ T) = inh := by
    ext F
    constructor
    · intro hF
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hF
      exact (hi _).mpr ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hU).2.2,
        fun hh => supporting_not_separating X hgp hh (hsep hU)⟩
    · intro hF
      obtain ⟨hs, hFT⟩ := (piece_inh X hk hgp hp F).mp hF
      have hFT' := (hi F).mp hF |>.1
      obtain ⟨hc, A, hA, B, hB, hne, hFA, hFB⟩ := (stacked_interior_separators X hk hgp hK hV F).mp hs
      have hTA := frozen_stacked_triple X hk hgp hK hV hs hA hB hT hne hFA hFB hFT'
      rcases hTA with rfl | rfl
      · have he := frozen_shared_inter (stacking_tile_card X hK T hT) (stacking_tile_card X hK B hB)
          hne.symm hc hFA hFB
        exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hne.symm, by rw [← he]; exact hc⟩, he.symm⟩
      · have he := frozen_shared_inter (stacking_tile_card X hK T hT) (stacking_tile_card X hK A hA)
          hne hc hFB hFA
        exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hne, by rw [← he]; exact hc⟩, he.symm⟩
  calc
    N.card = (N.image (fun U => U ∩ T)).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro A hA B hB he
      change A ∩ T = B ∩ T at he
      obtain ⟨hAK, hAT, hc⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBK, hBT, _⟩ := Finset.mem_filter.mp hB
      have hFB : A ∩ T ⊆ B := by rw [he]; exact Finset.inter_subset_left
      rcases frozen_stacked_triple X hk hgp hK hV (hsep hA) hAK hT hBK hAT
        Finset.inter_subset_left Finset.inter_subset_right hFB with he | he
      · exact he.symm
      · exact (hBT he).elim
    _ = inh.card := congrArg Finset.card himage

theorem stacked_hull_facets_iff_neighbours (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T : Finset (Fin n)} (hT : T ∈ K) :
    hullFacetCount X T ≤ k - 2 ↔ 3 ≤ (K.filter fun T' => T' ≠ T ∧ (T' ∩ T).card = k).card := by
  obtain ⟨inh, hp⟩ := (stacked_interior_pieces X hk hgp hK hV _).mpr ⟨T, hT, rfl⟩
  have hc := frozen_facet_partition X (stacking_tile_card X hK T hT)
    (stacked_interior_piece_inh X hk hgp hK hV hT hp)
  rw [frozen_neighbour_card X hk hgp hK hV hT hp]
  omega

end Laminar
