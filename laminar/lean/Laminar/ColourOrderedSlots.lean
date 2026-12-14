/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourSlotReconstruction
import Laminar.ColourOrderIndex

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.support_covered {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {a : Fin n} (ha : a ∈ S) : ∃ T ∈ K, a ∈ T := by
  induction h with
  | tile hc => exact ⟨_, Finset.mem_singleton_self _, ha⟩
  | @stack S F K p h hp hF hu ih =>
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨insert a F, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · obtain ⟨T, hT, haT⟩ := ih ha
      exact ⟨T, Finset.mem_insert_of_mem hT, haT⟩

lemma ColourOrder.mem_index {S A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (o : ColourOrder S K A B) (i : ℕ) (hi : i < o.tiles.length) : o.tiles[i] ∈ K := by
  have hm : o.tiles[i] ∈ o.tiles.toFinset := List.mem_toFinset.mpr (by simp)
  simpa only [o.cover] using hm

/-- The four slots on every ordered tile, with the running-intersection property retained. -/
theorem ColourOrder.exists_slots {A B : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack Finset.univ K) (o : ColourOrder Finset.univ K A B)
    {f : Fin n → Fin 4} (hf : ColourFrame K f) :
    ∃ s : ColourSlots n o.tiles.length, s.type = f ∧
      (∀ i, ∀ hi : i < o.tiles.length, ∀ k, s.slot i k ∈ o.tiles[i]) ∧ s.tiles = K := by
  classical
  have hex : ∀ i : Fin o.tiles.length, ∀ k : Fin 4,
      ∃ a : Fin n, a ∈ o.tiles[i.val] ∧ f a = k := by
    intro i k
    have hm : k ∈ (o.tiles[i.val]).image f := by
      rw [hf.image_tile h (o.mem_index i.val i.isLt)]
      exact Finset.mem_univ _
    exact Finset.mem_image.mp hm
  choose v hvm hvt using hex
  have htpos : 0 < o.tiles.length := List.length_pos_iff.mpr o.ne_nil
  let d : Fin n := v ⟨0, htpos⟩ 0
  let sl : ℕ → Fin 4 → Fin n := fun i k => if hi : i < o.tiles.length then v ⟨i, hi⟩ k else d
  have hmem : ∀ i, ∀ hi : i < o.tiles.length, ∀ k, sl i k ∈ o.tiles[i] := by
    intro i hi k
    simpa only [sl, dif_pos hi] using hvm ⟨i, hi⟩ k
  have htype : ∀ i, i < o.tiles.length → ∀ k, f (sl i k) = k := by
    intro i hi k
    simpa only [sl, dif_pos hi] using hvt ⟨i, hi⟩ k
  have htile : ∀ i, ∀ hi : i < o.tiles.length, Finset.univ.image (sl i) = o.tiles[i] := by
    intro i hi
    ext a
    constructor
    · rintro ha
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      exact hmem i hi k
    · intro ha
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_univ _, ?_⟩
      exact hf _ (o.mem_index i hi) (hmem i hi _) ha (htype i hi _)
  let s : ColourSlots n o.tiles.length := {
    slot := sl
    type := f
    typed := htype
    covers := by
      intro a
      obtain ⟨T, hT, haT⟩ := h.support_covered (Finset.mem_univ a)
      have hTl : T ∈ o.tiles := List.mem_toFinset.mp (o.cover.symm ▸ hT)
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hTl
      refine ⟨i, hi, f a, ?_⟩
      apply hf T hT
      · change sl i (f a) ∈ T
        rw [← he]
        exact hmem i hi (f a)
      · exact haT
      · exact htype i hi (f a)
    convex := by
      intro k i j l hij hjl hl he
      change sl i k = sl l k at he
      have hi : i < o.tiles.length := by omega
      have hj : j < o.tiles.length := by omega
      have hmid : sl i k ∈ o.tiles[j] :=
        (o.convex (sl i k)).getElem hi hj hl hij hjl (hmem i hi k)
          (by change sl i k ∈ o.tiles[l]; rw [he]; exact hmem l hl k)
      apply hf _ (o.mem_index j hj) hmid (hmem j hj k)
      exact (htype i hi k).trans (htype j hj k).symm }
  refine ⟨s, rfl, hmem, ?_⟩
  change (Finset.range o.tiles.length).image (fun i => Finset.univ.image (sl i)) = K
  apply Eq.trans (b := o.tiles.toFinset) ?_ o.cover
  ext T
  constructor
  · intro hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
    have hi' := Finset.mem_range.mp hi
    rw [htile i hi']
    exact List.mem_toFinset.mpr (by simp)
  · intro hT
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hT)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, (htile i hi).trans he⟩

end Laminar
