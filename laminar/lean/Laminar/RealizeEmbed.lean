/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeExtend
import Laminar.ColourRelabel

noncomputable section
open Classical
namespace Laminar
variable {m n k : ℕ}

lemma realize_stacking_map (Y : Config n k) (e : Fin m ↪ Fin n) {S : Finset (Fin m)}
    {K : Finset (Finset (Fin m))} (h : Stacking (fun i => Y (e i)) S K) :
    Stacking Y (S.map e) (K.image (Finset.map e)) := by
  induction h with
  | simplex hc =>
    rw [Finset.image_singleton]
    exact Stacking.simplex (by simpa using hc)
  | stack _ hp hb ih =>
    rw [Finset.map_insert, Finset.image_insert, Finset.map_insert]
    exact Stacking.stack ih (by simpa using hp) ((frozen_map_beyond Y e _ _ _).mpr hb)

lemma realize_gp_extend_initial (X : Config m k) (hgp : GeneralPosition X) (hm : k + 1 ≤ m)
    (hn : m ≤ n) : ∃ Y : Config n k, GeneralPosition Y ∧ ∀ i, Y (Fin.castLE hn i) = X i := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨X, hgp, fun i => rfl⟩
  | succ n hn ih =>
    obtain ⟨Y, hY, he⟩ := ih
    obtain ⟨y, _, hy⟩ := frozen_generic_point Y hY (by omega) isOpen_univ Set.univ_nonempty
    refine ⟨frozenAppend Y y, hy, ?_⟩
    intro i
    have hcast : Fin.castLE (by omega : m ≤ n+1) i = (Fin.castLE hn i).castSucc := rfl
    rw [hcast, frozen_append_old, he]

/-- A finite generic configuration extends along every embedding of its labels. -/
lemma realize_gp_extend (X : Config m k) (hgp : GeneralPosition X) (hm : k + 1 ≤ m)
    (e : Fin m ↪ Fin n) : ∃ Y : Config n k, GeneralPosition Y ∧ ∀ i, Y (e i) = X i := by
  have hn : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨Z, hZ, he⟩ := realize_gp_extend_initial X hgp hm hn
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e (Fin.castLE hn) e.injective (Fin.castLE_injective hn)
  exact ⟨fun i => Z (σ i), frozen_map_gp Z hZ σ.toEmbedding, fun i => by simp only [hσ i, he]⟩

lemma realize_embed_realization {K : Finset (Finset (Fin m))} (X : Config m 3)
    (hX : Realizes X K) (hm : 4 ≤ m) (e : Fin m ↪ Fin n) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y (Finset.univ.map e) (K.image (Finset.map e)) ∧
      ∀ i, Y (e i) = X i := by
  obtain ⟨Y, hY, he⟩ := realize_gp_extend X hX.1 hm e
  refine ⟨Y, hY, ?_, he⟩
  apply realize_stacking_map
  have hfun : (fun i => Y (e i)) = X := funext he
  rw [hfun]
  exact hX.2

lemma realize_separableOn_map (Y : Config n k) (e : Fin m ↪ Fin n) (S : Finset (Fin m))
    (c : Fin n → Bool) : SeparableOn Y (S.map e) c ↔
      SeparableOn (fun i => Y (e i)) S (fun i => c (e i)) := by
  simp only [SeparableOn, Finset.forall_mem_map]

end Laminar
