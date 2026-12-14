/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourBasic

noncomputable section
namespace Laminar
variable {m n : ℕ}

lemma TetStack.map {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (e : Fin n ↪ Fin m) : TetStack (S.map e) (K.image (Finset.map e)) := by
  classical
  induction h with
  | tile hc =>
    rw [Finset.image_singleton]
    exact TetStack.tile (by simpa using hc)
  | @stack S F K p h hp hF hu ih =>
    rw [Finset.map_insert, Finset.image_insert, Finset.map_insert]
    apply TetStack.stack ih (by simpa using hp) (by simpa using hF)
    obtain ⟨U, ⟨hU, hFU⟩, hu⟩ := hu
    refine ⟨U.map e, ⟨Finset.mem_image_of_mem _ hU, Finset.map_subset_map.mpr hFU⟩, ?_⟩
    rintro V ⟨hV, hFV⟩
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (Finset.map e) (hu W ⟨hW, Finset.map_subset_map.mp hFV⟩)

lemma TetStack.relabel {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (σ : Equiv.Perm (Fin n)) : TetStack (S.map σ.toEmbedding) (relabelTiles σ K) :=
  h.map σ.toEmbedding

lemma balanced_map_iff (e : Fin n ↪ Fin m) (K : Finset (Finset (Fin n))) (c : Fin m → Bool) :
    Balanced (K.image (Finset.map e)) c ↔ Balanced K (fun a => c (e a)) := by
  classical
  constructor
  · intro hc T hT
    have hh := hc (T.map e) (Finset.mem_image_of_mem _ hT)
    simpa [Finset.filter_map] using hh
  · intro hc T hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    simpa [Finset.filter_map] using hc U hU

lemma Balanced.relabel {K : Finset (Finset (Fin n))} {c : Fin n → Bool} (hc : Balanced K c)
    (σ : Equiv.Perm (Fin n)) : Balanced (relabelTiles σ K) (fun a => c (σ.symm a)) := by
  rw [relabelTiles, balanced_map_iff]
  simpa using hc

lemma colour_relabel_pair_filter (σ : Equiv.Perm (Fin n)) (K : Finset (Finset (Fin n))) (a b : Fin n) :
    ((relabelTiles σ K).filter fun T => a ∈ T ∧ b ∈ T) =
      (K.filter fun T => σ.symm a ∈ T ∧ σ.symm b ∈ T).image (Finset.map σ.toEmbedding) := by
  classical
  rw [relabelTiles, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro T hT
  simp

lemma Thin.relabel {K : Finset (Finset (Fin n))} {c : Fin n → Bool} (hc : Thin K c)
    (σ : Equiv.Perm (Fin n)) : Thin (relabelTiles σ K) (fun a => c (σ.symm a)) := by
  classical
  intro a b hab he
  rw [colour_relabel_pair_filter, Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
  exact hc (σ.symm a) (σ.symm b) (fun hh => hab (σ.symm.injective hh)) he

@[simp] lemma colour_relabel_inverse (σ : Equiv.Perm (Fin n)) (K : Finset (Finset (Fin n))) :
    relabelTiles σ.symm (relabelTiles σ K) = K := by
  classical
  rw [relabelTiles, relabelTiles, Finset.image_image]
  have he : (Finset.map σ.symm.toEmbedding ∘ Finset.map σ.toEmbedding) = id := by
    funext T
    ext a
    simp
  rw [he, Finset.image_id]

lemma colour_relabel_property_iff (σ : Equiv.Perm (Fin n)) (K : Finset (Finset (Fin n))) :
    (∃ c, Balanced (relabelTiles σ K) c ∧ Thin (relabelTiles σ K) c) ↔
      ∃ c, Balanced K c ∧ Thin K c := by
  constructor
  · rintro ⟨c, hc, ht⟩
    refine ⟨fun a => c (σ a), ?_, ?_⟩
    · simpa using hc.relabel σ.symm
    · simpa using ht.relabel σ.symm
  · rintro ⟨c, hc, ht⟩
    exact ⟨fun a => c (σ.symm a), hc.relabel σ, ht.relabel σ⟩

end Laminar
