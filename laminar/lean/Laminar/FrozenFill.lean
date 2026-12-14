/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenBoundary
import Laminar.FrozenCounting
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_facet_partition (X : Config n k) {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hT : T.card = k + 1)
    (hi : ∀ F, F ∈ inh ↔ F ⊆ T ∧ F.card = k ∧ ¬ SupportingIn X Finset.univ F) :
    hullFacetCount X T + inh.card = k + 1 := by
  have he : inh = (T.powersetCard k).filter (fun F => ¬ SupportingIn X Finset.univ F) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powersetCard, hi, and_assoc]
  have hs : {F : Finset (Fin n) | F ⊆ T ∧ F.card = k ∧ SupportingIn X Finset.univ F} =
      ↑((T.powersetCard k).filter (fun F => SupportingIn X Finset.univ F)) := by
    ext F
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_setOf_eq, and_assoc]
  unfold hullFacetCount
  rw [hs, Set.ncard_coe_finset, he, Finset.card_filter_add_card_filter_not,
    Finset.card_powersetCard, hT, Nat.choose_succ_self_right]

theorem stacked_interior_fill_iff (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T) ↔
      ∀ T ∈ K, (interiorPts X V T).Nonempty → hullFacetCount X T ≤ k - 2 := by
  rw [fill_iff_pieces_terminal X hk hgp]
  constructor
  · intro hall T hT hA
    obtain ⟨inh, hp⟩ := (stacked_interior_pieces X hk hgp hK hV _).mpr ⟨T, hT, rfl⟩
    have htc := stacking_tile_card X hK T hT
    have hi := stacked_interior_piece_inh X hk hgp hK hV hT hp
    have hsum := frozen_facet_partition X htc hi
    have hthree := (simplex_points_terminal_iff X (by omega) hgp htc hA
      (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun F hF => ⟨(hi F).mp hF |>.1, (hi F).mp hF |>.2.1⟩)).mp (hall _ _ hp)
    omega
  · intro hall C inh hp
    obtain ⟨T, hT, rfl⟩ := (stacked_interior_pieces X hk hgp hK hV C).mp ⟨inh, hp⟩
    have htc := stacking_tile_card X hK T hT
    by_cases hA : (interiorPts X V T).Nonempty
    · have hi := stacked_interior_piece_inh X hk hgp hK hV hT hp
      have hsum := frozen_facet_partition X htc hi
      have hbound := hall T hT hA
      exact (simplex_points_terminal_iff X (by omega) hgp htc hA
        (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun F hF => ⟨(hi F).mp hF |>.1, (hi F).mp hF |>.2.1⟩)).mpr (by omega)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [he, Finset.union_empty]
      exact terminal_of_card_le X inh (by omega)

theorem stacked_interior_fill_tiles (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    T = K.image fun t => t ∪ interiorPts X V t := by
  ext C
  rw [fill_tiles_eq_pieces X hk hgp ht hf, stacked_interior_pieces X hk hgp hK hV C]
  simp only [Finset.mem_image, eq_comm]

end Laminar
