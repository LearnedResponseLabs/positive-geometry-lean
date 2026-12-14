/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeGrowth
import Laminar.SectionAffine

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma realize_extend_one {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (X : Config n 3) (hgp : GeneralPosition X) (hstack : Stacking X S K) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y (insert p S) (insert (insert p F) K) ∧
      ∀ i ∈ S, X i = Y i := by
  have hFS : F ⊆ S := by
    obtain ⟨T, ⟨hT, hFT⟩, _⟩ := hu
    exact hFT.trans (h.tile_subset T hT)
  have hfacet := (stacking_facets X hgp hstack F).mpr ⟨hF, hu⟩
  obtain ⟨U, hU, hne, hb⟩ := frozen_beyond_open X (by omega : 1 ≤ 3) hgp h.card_lower hfacet
  have hn : 3 + 1 ≤ n := by
    have hcard := Finset.card_le_univ S
    have hl := h.card_lower
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨y, hy, hnew⟩ := realize_generic_update X hgp hn p hU hne
  let Y := Function.update X p y
  have he : ∀ i ∈ S, X i = Y i := by
    intro i hi
    exact (Function.update_of_ne (show i ≠ p from fun e => hp (e ▸ hi)) y X).symm
  refine ⟨Y, hnew, Stacking.stack (realize_stacking_congr hstack he) hp ?_, he⟩
  refine ⟨realize_supporting_congr he hfacet, ?_, ?_⟩
  · intro f hz hpos
    change f (Function.update X p y p) < 0
    rw [Function.update_self]
    exact (hb y hy).1 f (fun a ha => by rw [he a (hFS ha)]; exact hz a ha)
      (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)
  · intro G hG hn f hz hpos
    change 0 < f (Function.update X p y p)
    rw [Function.update_self]
    exact (hb y hy).2 G (realize_supporting_congr (fun a ha => (he a ha).symm) hG) hn f
      (fun a ha => by rw [he a (hG.1 ha)]; exact hz a ha)
      (fun a ha hn => by rw [he a ha]; exact hpos a ha hn)

lemma RealizeGrowth.realize {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B)
    (X : Config n 3) (hgp : GeneralPosition X) (hstack : Stacking X A B) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y S K ∧ ∀ i ∈ A, X i = Y i := by
  induction g with
  | refl => exact ⟨X, hgp, hstack, fun _ _ => rfl⟩
  | @stack S F B K p g hp hF hu ih =>
    obtain ⟨Y, hY, hsY, he⟩ := ih hA hstack
    obtain ⟨Z, hZ, hsZ, he'⟩ := realize_extend_one (g.tetStack hA) hp hF hu Y hY hsY
    exact ⟨Z, hZ, hsZ, fun i hi => (he i hi).trans (he' i (g.labels hi))⟩

lemma realize_separable_restrict {A S : Finset (Fin n)} {X Y : Config n 3}
    {c : Fin n → Bool} (hAS : A ⊆ S) (he : ∀ i ∈ A, X i = Y i)
    (hs : SeparableOn Y S c) : SeparableOn X A c := by
  obtain ⟨g, hg⟩ := hs
  refine ⟨g, fun i hi => ?_⟩
  rw [he i hi]
  exact hg i (hAS hi)

/-- An existing obstruction survives all later stacking steps. -/
lemma RealizeGrowth.keep_block {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B)
    (X : Config n 3) (hgp : GeneralPosition X) (hstack : Stacking X A B) {c : Fin n → Bool}
    (hb : ¬ SeparableOn X A c) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y S K ∧ ¬ SeparableOn Y S c := by
  obtain ⟨Y, hY, hsY, he⟩ := g.realize hA X hgp hstack
  exact ⟨Y, hY, hsY, fun hs => hb (realize_separable_restrict g.labels he hs)⟩

end Laminar
