/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourEncoding
import Laminar.ColourBinaryWords

noncomputable section
namespace Laminar

theorem ColourSlots.thin_of_avoided_letter {n t : ℕ} (s : ColourSlots n t)
    {A B : Finset (Fin n)} (o : ColourOrder Finset.univ s.tiles A B)
    (hlen : o.tiles.length = t)
    (halign : ∀ i, ∀ hi : i < o.tiles.length, s.tile i = o.tiles[i])
    (v : ℕ → Fin 4)
    (hv : ∀ i, i + 1 < t → ∀ k, s.slot i k = s.slot (i + 1) k ↔ k ≠ v i)
    (hne : ∀ i, i + 2 < t → v i ≠ v (i + 1)) (k : Fin 3)
    (havoid : ∀ i, i + 2 < t → colourTypeLetter (v i) (v (i + 1)) ≠ k) :
    Thin s.tiles (fun a => colourTypeColour k (s.type a)) := by
  apply o.thin_of_triples
  intro left U V W right he a b hab hc hp
  let i := left.length
  have hi : i + 2 < t := by
    have hh := congrArg List.length he
    simp only [List.length_append, List.length_cons] at hh
    omega
  have hU : s.tile i = U := (halign i (by omega)).trans (by simp [he, i])
  have hV : s.tile (i + 1) = V := (halign (i + 1) (by omega)).trans (by simp [he, i])
  have hW : s.tile (i + 2) = W := (halign (i + 2) (by omega)).trans (by simp [he, i])
  have ha : a ∈ s.tile i ∩ s.tile (i + 1) ∩ s.tile (i + 2) := by
    rw [hU, hV, hW]
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp.1, hp.2.2.1⟩, hp.2.2.2.2.1⟩
  have hb : b ∈ s.tile i ∩ s.tile (i + 1) ∩ s.tile (i + 2) := by
    rw [hU, hV, hW]
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp.2.1, hp.2.2.2.1⟩, hp.2.2.2.2.2⟩
  have hat : a ∈ s.tile i := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
  have hbt : b ∈ s.tile i := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
  have ht : s.type a ≠ s.type b := fun heq => hab (s.type_injOn (by omega) hat hbt heq)
  have hletter := (colourTypeLetter_mono k (s.type a) (s.type b) ht).mp hc
  exact havoid i hi ((s.triple_letter v hv hi (hne i hi) hab ha hb).symm.trans hletter)

theorem colourWordSlots_thin {n : ℕ} (hn : 4 ≤ n) (v : ℕ → Fin 4)
    (hv : ∀ j, j + 5 < n → v j ≠ v (j + 1)) (k : Fin 3)
    (havoid : ∀ j, j + 5 < n → colourTypeLetter (v j) (v (j + 1)) ≠ k) :
    ∃ c, Balanced (colourWordSlots n hn v).tiles c ∧ Thin (colourWordSlots n hn v).tiles c := by
  let s := colourWordSlots n hn v
  have hs := colourWordSlots_stacked hn v hv
  refine ⟨fun a => colourTypeColour k (s.type a), s.frame.type_balanced hs k, ?_⟩
  have hsupport : colourWordSupport n (n - 4) = Finset.univ := by
    ext a
    simp only [colourWordSupport, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hfill : colourWordFill n hn v (n - 4) = s.tiles := by
    dsimp [s, colourWordFill, ColourSlots.tiles, colourWordSlots, colourWordTile]
    congr 2
    omega
  have ho := colourWordFill_ordered hn v (n - 4) (by omega)
  rw [hsupport, hfill] at ho
  obtain ⟨o, ho⟩ := ho
  have hlen : o.tiles.length = n - 3 := by rw [ho]; simp; omega
  apply s.thin_of_avoided_letter o hlen
  · intro i hi
    simp only [ho, List.getElem_map, List.getElem_range]
    rfl
  · intro i hi l
    exact colourWordSlot_step hn v i (by omega) l
  · intro i hi
    exact hv i (by omega)
  · intro i hi
    exact havoid i (by omega)

end Laminar
