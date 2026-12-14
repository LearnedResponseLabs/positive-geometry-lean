/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistDefs
import Laminar.RealizeGrowth
import Laminar.StackFacesCap
import Laminar.StackFacesGraph
import Laminar.StackConvex

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

/-- Remove an abstract leaf using its three geometric neighbours. -/
lemma coexist_remove_data {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃ T ∈ K, F ⊆ T)
    (X : Config n 3) (hgp : GeneralPosition X)
    (hc : ∀ a ∈ insert p S, X a ∉ convexHull ℝ (X '' (↑((insert p S).erase a) : Set (Fin n))))
    (he : ∀ a ∈ insert p S, ∀ b ∈ insert p S,
      HullFaceIn X (insert p S) {a,b} ↔ ∃ T ∈ insert (insert p F) K, a ∈ T ∧ b ∈ T) :
    BeyondOnly X S F p ∧
      (∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n)))) ∧
      (∀ a ∈ S, ∀ b ∈ S, HullFaceIn X S {a,b} ↔ ∃ T ∈ K, a ∈ T ∧ b ∈ T) := by
  obtain ⟨U, hUK, hFU⟩ := hu
  have hFS : F ⊆ S := hFU.trans (h.tile_subset U hUK)
  have hcard : 3 + 2 ≤ (insert p S).card := by
    rw [Finset.card_insert_of_notMem hp]
    have := h.card_lower
    omega
  have hN : ∀ w, w ∈ F ↔ w ∈ insert p S ∧ w ≠ p ∧ HullFaceIn X (insert p S) {p,w} := by
    intro w
    constructor
    · intro hw
      have hwS := hFS hw
      refine ⟨Finset.mem_insert_of_mem hwS, fun heq => hp (heq ▸ hwS), ?_⟩
      exact (he p (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hwS)).mpr
        ⟨insert p F, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hw⟩
    · rintro ⟨hw, hwp, hf⟩
      obtain ⟨T, hT, hpT, hwT⟩ := (he p (Finset.mem_insert_self _ _) w hw).mp hf
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact (Finset.mem_insert.mp hwT).resolve_left hwp
      · exact (hp (h.tile_subset T hT hpT)).elim
  have hb : BeyondOnly X S F p := by
    have hh := beyondOnly_of_degree X (by omega : 2 ≤ 3) hgp
      (Finset.mem_insert_self p S) hcard hc hN hF
    simpa [Finset.erase_insert, hp] using hh
  refine ⟨hb, ?_, ?_⟩
  · intro a ha hmem
    apply hc a (Finset.mem_insert_of_mem ha)
    apply labels_hull_mono X ?_ hmem
    intro b hb
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1,
      Finset.mem_insert_of_mem (Finset.mem_erase.mp hb).2⟩
  · intro a ha b hbb
    rw [← stackFaces_pair_old X (by omega : 3 ≤ 3) hgp h.card_lower hp hb ha hbb,
      he a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hbb)]
    constructor
    · rintro ⟨T, hT, haT, hbT⟩
      rcases Finset.mem_insert.mp hT with rfl | hT
      · have haF := (Finset.mem_insert.mp haT).resolve_left (fun heq => hp (heq ▸ ha))
        have hbF := (Finset.mem_insert.mp hbT).resolve_left (fun heq => hp (heq ▸ hbb))
        exact ⟨U, hUK, hFU haF, hFU hbF⟩
      · exact ⟨T, hT, haT, hbT⟩
    · rintro ⟨T, hT, haT, hbT⟩
      exact ⟨T, Finset.mem_insert_of_mem hT, haT, hbT⟩

/-- The abstract stacking order is realized whenever its edge graph is the
geometric hull graph and every labelled point is a vertex. -/
lemma coexist_stacking_from_graph (X : Config n 3) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : TetStack S K)
    (hc : ∀ a ∈ S, X a ∉ convexHull ℝ (X '' (↑(S.erase a) : Set (Fin n))))
    (he : ∀ a ∈ S, ∀ b ∈ S, HullFaceIn X S {a,b} ↔ ∃ T ∈ K, a ∈ T ∧ b ∈ T) :
    Stacking X S K := by
  induction hK with
  | tile hT => exact Stacking.simplex hT
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, _⟩ := hu
    obtain ⟨hb, hcOld, heOld⟩ := coexist_remove_data h hp hF ⟨U, hUK, hFU⟩ X hgp hc he
    exact Stacking.stack (ih hcOld heOld) hp hb

lemma coexist_unstack (X : Config n 3) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! T, T ∈ K ∧ F ⊆ T)
    (hs : Stacking X (insert p S) (insert (insert p F) K)) : Stacking X S K := by
  obtain ⟨U, ⟨hUK, hFU⟩, _⟩ := hu
  obtain ⟨_, hc, he⟩ := coexist_remove_data h hp hF ⟨U, hUK, hFU⟩ X hgp
    (stacking_vertices X (by omega) hgp hs)
    (fun a _ b _ => stackFaces_stacking_pairs X (by omega) hgp hs a b)
  exact coexist_stacking_from_graph X hgp h hc he

/-- A realization restricts to every abstract growth prefix, including a prefix
obtained by reordering the original stacking. -/
lemma RealizeGrowth.coexist_restrict {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B)
    (X : Config n 3) (hgp : GeneralPosition X) (hs : Stacking X S K) : Stacking X A B := by
  induction g with
  | refl => exact hs
  | @stack S F B K p g hp hF hu ih =>
    exact ih hA (coexist_unstack X hgp (g.tetStack hA) hp hF hu hs)

end Laminar
