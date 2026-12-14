/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenDefs
import Laminar.FrozenFixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem simplex_points_terminal_iff (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T A : Finset (Fin n)} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1) (hA : A.Nonempty)
    (hin : ∀ a ∈ A, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    Terminal X (T ∪ A) inh ↔ 3 ≤ inh.card := by
  sorry

theorem simplex_point_admissible_iff (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} {p : Fin n} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1)
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) (τ : Finset (Fin n)) :
    AdmissibleSplit X (insert p T) inh τ ↔
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ τ = insert p ((T.erase x).erase y) ∧ ∀ F ∈ inh, x ∉ F ∨ y ∉ F := by
  sorry

theorem simplex_point_admissible_card (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} {p : Fin n} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1)
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    {τ : Finset (Fin n) | AdmissibleSplit X (insert p T) inh τ}.ncard = (k + 1 - inh.card).choose (k - 1) := by
  sorry

theorem stacked_interior_separators (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) (τ : Finset (Fin n)) :
    SeparatingIn X Finset.univ τ ↔ τ.card = k ∧ ∃ s₁ ∈ K, ∃ s₂ ∈ K, s₁ ≠ s₂ ∧ τ ⊆ s₁ ∧ τ ⊆ s₂ := by
  sorry

theorem stacked_interior_pieces (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) (C : Finset (Fin n)) :
    (∃ inh, Piece X C inh) ↔ ∃ T ∈ K, C = T ∪ interiorPts X V T := by
  sorry

theorem stacked_interior_piece_inh (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T : Finset (Fin n)} (hT : T ∈ K) {inh : Finset (Finset (Fin n))} (hp : Piece X (T ∪ interiorPts X V T) inh)
    (F : Finset (Fin n)) :
    F ∈ inh ↔ F ⊆ T ∧ F.card = k ∧ ¬ SupportingIn X Finset.univ F := by
  sorry

theorem stacked_interior_fill_iff (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T) ↔
      ∀ T ∈ K, (interiorPts X V T).Nonempty → hullFacetCount X T ≤ k - 2 := by
  sorry

theorem stacked_interior_fill_tiles (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    T = K.image fun t => t ∪ interiorPts X V t := by
  sorry

theorem stacked_hull_facets_iff_neighbours (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {V : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : Stacking X V K)
    (hV : ∀ a, a ∉ V → ∃ T ∈ K, X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {T : Finset (Fin n)} (hT : T ∈ K) :
    hullFacetCount X T ≤ k - 2 ↔ 3 ≤ (K.filter fun T' => T' ≠ T ∧ (T' ∩ T).card = k).card := by
  sorry

theorem one_point_fill (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {V : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} {p : Fin n} {T : Finset (Fin n)} (hK : Stacking X V K)
    (hV : V = Finset.univ.erase p) (hT : T ∈ K) (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))) :
    ((∃ T' Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T' Sp ∧ Fills X Finset.univ T') ↔
        hullFacetCount X T ≤ k - 2) ∧
      ∀ T' Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T' Sp → Fills X Finset.univ T' →
        T' = insert (insert p T) (K.erase T) := by
  sorry

theorem one_point_piece_splits (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {V : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} {p : Fin n} {T : Finset (Fin n)} (hK : Stacking X V K)
    (hV : V = Finset.univ.erase p) (hT : T ∈ K) (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    {inh : Finset (Finset (Fin n))} (hpc : Piece X (insert p T) inh) :
    {τ : Finset (Fin n) | AdmissibleSplit X (insert p T) inh τ}.ncard = (hullFacetCount X T).choose (k - 1) ∧
      ∀ τ : Finset (Fin n), AdmissibleSplit X (insert p T) inh τ → p ∈ τ := by
  sorry

theorem capping_fill (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {caps : Finset (Finset (Fin n))} (hcap : Capping X C Finset.univ caps)
    (hsep : ∀ τ : Finset (Fin n), ¬ SeparatingIn X C τ)
    (hedge : ∀ a b : Fin n, CoreEdge X C a b → ∃ t ∈ caps, a ∈ t ∧ b ∈ t) :
    ∃ Sp : Finset (Finset (Fin n)),
      Tiling X Finset.univ ∅ (insert C caps) Sp ∧ Fills X Finset.univ (insert C caps) := by
  sorry

theorem frozen_tile_iff {m : ℕ} (C : Config m k) (hk : 3 ≤ k) (hm : k + 1 < m) (hgp : GeneralPosition C) :
    (∃ (n : ℕ) (X : Config n k) (e : Fin m ↪ Fin n) (T Sp : Finset (Finset (Fin n))),
        GeneralPosition X ∧ (∀ i, X (e i) = C i) ∧ Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T ∧
          Finset.univ.map e ∈ T) ↔
      ∀ τ : Finset (Fin m), ¬ SeparatingIn C Finset.univ τ := by
  sorry

end Laminar
namespace Laminar.FrozenFixtures
open Laminar

theorem tetraCaps_fill :
    Tiling tetraCaps Finset.univ ∅ tetraCapsTiles tetraCapsSplits ∧ Fills tetraCaps Finset.univ tetraCapsTiles := by
  sorry

theorem octa4_edges_parity :
    ∀ a ∈ octaCore, ∀ b ∈ octaCore, CoreEdge octa4 octaCore a b ↔ ∃! t, t ∈ octa4Caps ∧ a ∈ t ∧ b ∈ t := by
  sorry

theorem octa4_fill :
    Tiling octa4 Finset.univ ∅ (insert octaCore octa4Caps) octa4Splits ∧
      Fills octa4 Finset.univ (insert octaCore octa4Caps) := by
  sorry

end Laminar.FrozenFixtures
