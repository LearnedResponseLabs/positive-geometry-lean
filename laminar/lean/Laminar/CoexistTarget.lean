/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistOpen
import Laminar.CoexistRestriction
import Laminar.RealizeSeparable
import Laminar.ColourExtend

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

/-- Extend a separating realization from any specified growth prefix, keeping
the coordinates of that prefix. -/
lemma RealizeGrowth.coexist_separable {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B)
    (X : Config n 3) (hgp : GeneralPosition X) (hs : Stacking X A B)
    {c : Fin n → Bool} (hsep : SeparableOn X A c) (hc : Balanced K c) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y S K ∧ SeparableOn Y S c ∧
      ∀ i ∈ A, X i = Y i := by
  induction g with
  | refl => exact ⟨X, hgp, hs, hsep, fun _ _ => rfl⟩
  | @stack S F B K p g hp hF hu ih =>
    obtain ⟨Y, hY, hsY, hsepY, he⟩ := ih hA hs (balanced_insert_iff.mp hc).1
    obtain ⟨f, hf⟩ := hsepY
    have hS := g.tetStack hA
    have hFS : F ⊆ S := by
      obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
      exact hFT.trans (hS.tile_subset T hT)
    obtain ⟨a, ha, hac⟩ := realize_face_colour hS hp hF hu hc
    let O : Set (Fin 3 → ℝ) := if c p then {y | 0 < f y} else {y | f y < 0}
    have hO : IsOpen O := by
      cases hcp : c p
      · simpa [O, hcp] using isOpen_lt f.continuous_of_finiteDimensional (continuous_const (y := (0 : ℝ)))
      · simpa [O, hcp] using isOpen_lt (continuous_const (y := (0 : ℝ))) f.continuous_of_finiteDimensional
    have haO : Y a ∈ O := by
      cases hcp : c p
      · simpa [O, hcp] using (hf a (hFS ha)).2 (hac.trans hcp)
      · simpa [O, hcp] using (hf a (hFS ha)).1 (hac.trans hcp)
    obtain ⟨Z, hZ, hsZ, heZ, hZO⟩ := coexist_extend_in_open hS hp hF hu Y hY hsY hO
      ⟨Y a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩, haO⟩
    refine ⟨Z, hZ, hsZ, ⟨f, ?_⟩, fun i hi => (he i hi).trans (heZ i (g.labels hi))⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      cases hcp : c p <;> simpa [O, hcp] using hZO
    · rw [← heZ i hi]
      exact hf i hi

/-- The target of the path can be chosen to retain every coordinate of any
selected first tile of the starting realization. -/
lemma coexist_separable_fixed_tile {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) {X : Config n 3} (hX : Realizes X K)
    {T : Finset (Fin n)} (hT : T ∈ K) :
    ∃ Y : Config n 3, Realizes Y K ∧ Separable Y c ∧ ∀ i ∈ T, X i = Y i := by
  have hTc := hK.tile_card T hT
  obtain ⟨Y, hY, hsY, ⟨f, hf⟩, he⟩ :=
    (realize_growth_root hK hT).coexist_separable (TetStack.tile hTc) X hX.1
      (Stacking.simplex hTc) (realize_simplex_separable X hX.1 hTc c) hc
  exact ⟨Y, ⟨hY, hsY⟩,
    (separable_iff_strictlySeparates Y c).mpr ⟨f, fun i => hf i (Finset.mem_univ _)⟩, he⟩

end Laminar
