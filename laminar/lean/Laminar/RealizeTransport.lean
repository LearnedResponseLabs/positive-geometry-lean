/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeSevenNormalize

noncomputable section
open Classical
namespace Laminar
variable {m n : ℕ}

lemma realize_spine_map {K : Finset (Finset (Fin m))} {a b : Fin m} (hs : IsSpine K a b)
    (e : Fin m ↪ Fin n) : IsSpine (K.image (Finset.map e)) (e a) (e b) := by
  refine ⟨fun he => hs.1 (e.injective he), ?_⟩
  intro T hT
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
  exact ⟨Finset.mem_map.mpr ⟨a,(hs.2 U hU).1,rfl⟩, Finset.mem_map.mpr ⟨b,(hs.2 U hU).2,rfl⟩⟩

lemma realize_relabel_block_all {K : Finset (Finset (Fin m))} (X : Config m 3)
    (hX : Realizes X K) (hb : ∀ c : Fin m → Bool, Balanced K c → ¬ Separable X c)
    (σ : Equiv.Perm (Fin m)) :
    ∃ Y : Config m 3, Realizes Y (relabelTiles σ K) ∧
      ∀ c : Fin m → Bool, Balanced (relabelTiles σ K) c → ¬ Separable Y c := by
  let Y : Config m 3 := fun i => X (σ.symm i)
  have hY : GeneralPosition Y := frozen_map_gp X hX.1 σ.symm.toEmbedding
  have he : (fun i => Y (σ i)) = X := by funext i; simp [Y]
  have hu : (Finset.univ : Finset (Fin m)).map σ.toEmbedding = Finset.univ := by ext i; simp
  have hs := realize_stacking_map Y σ.toEmbedding (he.symm ▸ hX.2)
  rw [hu] at hs
  refine ⟨Y, ⟨hY,hs⟩, ?_⟩
  intro c hc hsep
  have hc' := (balanced_map_iff σ.toEmbedding K c).mp hc
  apply hb (fun i => c (σ i)) hc'
  have hsep' := (realize_separable_perm Y c σ).mpr hsep
  rwa [he] at hsep'

lemma realize_embed_block_all {K : Finset (Finset (Fin m))} (X : Config m 3)
    (hX : Realizes X K) (hb : ∀ c : Fin m → Bool, Balanced K c → ¬ Separable X c)
    (hm : 4 ≤ m) (e : Fin m ↪ Fin n) :
    ∃ Y : Config n 3, GeneralPosition Y ∧ Stacking Y (Finset.univ.map e) (K.image (Finset.map e)) ∧
      ∀ c : Fin n → Bool, Balanced (K.image (Finset.map e)) c → ¬ SeparableOn Y (Finset.univ.map e) c := by
  obtain ⟨Y,hY,hsY,heY⟩ := realize_embed_realization X hX hm e
  refine ⟨Y,hY,hsY,?_⟩
  intro c hc hsep
  have hc' := (balanced_map_iff e K c).mp hc
  apply hb (fun i => c (e i)) hc'
  rw [realize_separableOn_map] at hsep
  have he : (fun i => Y (e i)) = X := funext heY
  rw [he, realize_separableOn_univ] at hsep
  exact hsep

lemma realize_attach_block_all (G : Finset (Fin 6)) (hG : G.card = 3)
    (hu : ∃! T, T ∈ realizeBook6 ∧ G ⊆ T) (hn : ¬ ∃ a b, IsSpine (realizeAttach7 G) a b) :
    ∃ X : Config 7 3, Realizes X (realizeAttach7 G) ∧
      ∀ c : Fin 7 → Bool, Balanced (realizeAttach7 G) c → ¬ Separable X c := by
  obtain ⟨j,hj⟩ := realize_normal7 G hG hu hn
  rcases hj with he | he
  · rw [he]
    exact realize_relabel_block_all realizePath7 realizePath7_realizes realizePath7_blocks (realizeNorm7 j)
  · rw [he]
    exact realize_relabel_block_all realizeStar7 realizeStar7_realizes realizeStar7_blocks (realizeNorm7 j)

end Laminar
