/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillDefs
import Laminar.FillFixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {n k : ℕ}

theorem tiling_exists (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) :
    ∃ T Sp : Finset (Finset (Fin n)), Tiling X C inh T Sp := by
  sorry

theorem tiling_tile_reached (X : Config n k) {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (hr : Reached X C inh) (ht : Tiling X C inh T Sp) :
    ∀ t ∈ T, ∃ inh' : Finset (Finset (Fin n)), Reached X t inh' ∧ Terminal X t inh' := by
  sorry

theorem tiling_laminar (X : Config n k) {C : Finset (Fin n)} {inh T Sp : Finset (Finset (Fin n))}
    (ht : Tiling X C inh T Sp) :
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      Disjoint (interior (convexHull ℝ (X '' (t₁ : Set (Fin n)))))
        (interior (convexHull ℝ (X '' (t₂ : Set (Fin n))))) := by
  sorry

theorem fill_split_separating (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ τ ∈ Sp, SeparatingIn X Finset.univ τ := by
  sorry

theorem fill_splits_eq (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ τ : Finset (Fin n), τ ∈ Sp ↔ SeparatingIn X Finset.univ τ := by
  sorry

theorem piece_inh (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hp : Piece X C inh) :
    ∀ σ : Finset (Fin n), σ ∈ inh ↔ SeparatingIn X Finset.univ σ ∧ σ ⊆ C := by
  sorry

theorem fill_tiles_eq_pieces (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T Sp : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T) :
    ∀ C : Finset (Fin n), C ∈ T ↔ ∃ inh : Finset (Finset (Fin n)), Piece X C inh := by
  sorry

theorem fill_unique (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {T T' Sp Sp' : Finset (Finset (Fin n))} (ht : Tiling X Finset.univ ∅ T Sp) (hf : Fills X Finset.univ T)
    (ht' : Tiling X Finset.univ ∅ T' Sp') (hf' : Fills X Finset.univ T') : T = T' := by
  sorry

theorem fill_iff_pieces_terminal (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    (∃ T Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ T Sp ∧ Fills X Finset.univ T) ↔
      ∀ (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))), Piece X C inh → Terminal X C inh := by
  sorry

theorem pieces_ncard (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) :
    {C : Finset (Fin n) | ∃ inh, Piece X C inh}.ncard =
      {τ : Finset (Fin n) | SeparatingIn X Finset.univ τ}.ncard + 1 := by
  sorry

end Laminar
namespace Laminar.FillFixtures
open Laminar Laminar.SeparatorFixtures Laminar.CellFixtures

theorem stack6_fill : Tiling stack6 Finset.univ ∅ stack6Tiles stack6Splits ∧ Fills stack6 Finset.univ stack6Tiles := by
  sorry

theorem tetraPlus_no_fill :
    ¬ ∃ T Sp : Finset (Finset (Fin 5)), Tiling tetraPlus Finset.univ ∅ T Sp ∧ Fills tetraPlus Finset.univ T := by
  sorry

end Laminar.FillFixtures
