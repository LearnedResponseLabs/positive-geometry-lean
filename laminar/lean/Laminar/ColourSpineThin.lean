/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourTwoThin

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.spine_edge_bound {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {a b x : Fin n} (hs : IsSpine K a b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (K.filter fun T => a ∈ T ∧ x ∈ T).card ≤ 2 := by
  classical
  have he : (K.filter fun T => a ∈ T ∧ x ∈ T) = K.filter fun T => ({a,b,x} : Finset (Fin n)) ⊆ T := by
    apply Finset.filter_congr
    intro T hT
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, (hs.2 T hT).1, (hs.2 T hT).2]
  rw [he]
  apply h.face_multiplicity
  simp [hs.1, hxa.symm, hxb.symm]

lemma Balanced.mono_pair_hits_spine {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {c : Fin n → Bool} (hc : Balanced K c) {a b x y : Fin n}
    (hs : IsSpine K a b) (hcol : c a ≠ c b) (hxy : x ≠ y) (heq : c x = c y)
    (hedge : ∃ T ∈ K, x ∈ T ∧ y ∈ T) : x = a ∨ x = b ∨ y = a ∨ y = b := by
  classical
  obtain ⟨T, hT, hxT, hyT⟩ := hedge
  by_contra! hn
  obtain ⟨hxa, hxb, hya, hyb⟩ := hn
  have bad (z : Fin n) (hz : z ∈ T) (hzx : z ≠ x) (hzy : z ≠ y) (hzc : c z = c x) : False := by
    have hsub : {z,x,y} ⊆ T.filter fun u => c u = c x := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
      exact ⟨⟨hz, hzc⟩, ⟨hxT, by trivial⟩, ⟨hyT, heq.symm⟩⟩
    have hh := Finset.card_le_card hsub
    rw [hc.filter_card h (c x) hT] at hh
    simp [hzx, hzy, hxy] at hh
  have hz := (by decide : ∀ u v w : Bool, u ≠ v → u = w ∨ v = w) (c a) (c b) (c x) hcol
  rcases hz with hz | hz
  · exact bad a (hs.2 T hT).1 hxa.symm hya.symm hz
  · exact bad b (hs.2 T hT).2 hxb.symm hyb.symm hz

lemma TetStack.spine_thin_iff {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) (hK : 3 ≤ K.card) {c : Fin n → Bool} (hc : Balanced K c)
    {a b : Fin n} (hs : IsSpine K a b) : Thin K c ↔ c a ≠ c b := by
  classical
  constructor
  · intro ht
    exact ht.spine_mixed hK hs
  · intro hcol
    have bound (u v : Fin n) (hu : u = a ∨ u = b) (huv : u ≠ v) (hcv : c u = c v) :
        (K.filter fun T => u ∈ T ∧ v ∈ T).card ≤ 2 := by
      rcases hu with rfl | rfl
      · exact h.spine_edge_bound hs huv.symm (fun he => hcol (he ▸ hcv))
      · exact h.spine_edge_bound ⟨hs.1.symm, fun T hT => (hs.2 T hT).symm⟩ huv.symm
          (fun he => hcol (he ▸ hcv).symm)
    intro x y hxy hceq
    by_cases he : ∃ T ∈ K, x ∈ T ∧ y ∈ T
    · rcases hc.mono_pair_hits_spine h hs hcol hxy hceq he with hx | hx | hy | hy
      · exact bound x y (Or.inl hx) hxy hceq
      · exact bound x y (Or.inr hx) hxy hceq
      · simpa only [and_comm] using bound y x (Or.inl hy) hxy.symm hceq.symm
      · simpa only [and_comm] using bound y x (Or.inr hy) hxy.symm hceq.symm
    · have hempty : (K.filter fun T => x ∈ T ∧ y ∈ T) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro T hT
        exact he ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
      simp [hempty]

end Laminar
