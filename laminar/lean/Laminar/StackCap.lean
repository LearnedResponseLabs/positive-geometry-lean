/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.PieceTree
import Laminar.FillFirstSplit

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

/-- A one-simplex side of a separating cut is a geometric stacking cap. -/
lemma separator_cap_beyond (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh F g) (hs : SeparatingIn X C F)
    {p : Fin n} (hp : p ∈ C) (hpg : 0 < g (X p)) :
    BeyondOnly X (childPts X C F (-g)) F p := by
  classical
  let S := childPts X C F (-g)
  have hFS : SupportingIn X S F := child_cut_supporting X (splitWitness_neg X hw)
  have hc : k + 1 ≤ S.card := child_card_lower X (splitWitness_neg X hw)
  have hpF : p ∉ F := fun hh => hpg.ne' (hw.2.2.1 p hh)
  have hpS : p ∉ S := by
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · have := (Finset.mem_filter.mp hh).2
      change 0 < -g (X p) at this
      linarith
    · exact hpF hh
  have hnon : ∀ a ∈ S, 0 ≤ -g (X a) := by
    intro a ha
    exact (childPts_mem_iff X hgp (splitWitness_neg X hw) a).mp ha |>.2
  have hstrict : ∀ a ∈ S, a ∉ F → 0 < -g (X a) := by
    intro a ha haF
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp ha).resolve_right haF)).2
  refine ⟨hFS, ?_, ?_⟩
  · intro f hf hfpos
    obtain ⟨q, hqS, hqF⟩ := supporting_extra_label X hc hFS
    have hqg := hstrict q hqS hqF
    obtain ⟨r, hr⟩ := form_multiple_on X hgp hw.2.1 f (-g) hf
      (by intro a ha; change -g (X a) = 0; rw [hw.2.2.1 a ha, neg_zero]) hqg.ne'
    have hqf := hfpos q hqS hqF
    rw [hr] at hqf ⊢
    change 0 < r * -g (X q) at hqf
    change r * -g (X p) < 0
    have hrpos : 0 < r := (mul_pos_iff.mp hqf).resolve_right (by rintro ⟨_,hh⟩; linarith) |>.1
    exact mul_neg_of_pos_of_neg hrpos (neg_neg_of_pos hpg)
  · intro G hG hne f hf hfpos
    obtain ⟨a, haG, haF⟩ : ∃ a ∈ G, a ∉ F := by
      by_contra! hn
      exact hne (Finset.eq_of_subset_of_card_le hn (by rw [hG.2.1, hw.2.1]))
    have haS := hG.1 haG
    have hag : g (X a) < 0 := neg_pos.mp (hstrict a haS haF)
    have hfa := hf a haG
    let d := g (X p) - g (X a)
    have hd : 0 < d := by dsimp [d]; linarith
    let u := g (X p) / d
    let v := -g (X a) / d
    have hu : 0 < u := div_pos hpg hd
    have hv : 0 < v := div_pos (neg_pos.mpr hag) hd
    have huv : u + v = 1 := by
      dsimp only [u,v]
      rw [← add_div]
      change d / d = 1
      exact div_self hd.ne'
    let y := u • X a + v • X p
    have hyC : y ∈ convexHull ℝ (X '' (C : Set (Fin n))) :=
      (convex_convexHull ℝ (X '' (C : Set (Fin n)))) (subset_convexHull ℝ _ ⟨a, childPts_subset X (splitWitness_neg X hw) haS, rfl⟩)
        (subset_convexHull ℝ _ ⟨p,hp,rfl⟩) hu.le hv.le huv
    have hyg : g y = 0 := by
      rw [show y = u • X a + v • X p from rfl, affine_combo g _ _ _ _ huv]
      dsimp [u,v,d]
      field_simp
      ring
    have hyF : y ∈ convexHull ℝ (X '' (F : Set (Fin n))) :=
      separating_section X hgp (splitWitness_empty X hw) hs ▸ ⟨hyC,hyg⟩
    have hfn : ∀ b ∈ S, 0 ≤ f (X b) := by
      intro b hb
      by_cases hbG : b ∈ G
      · exact (hf b hbG).ge
      · exact (hfpos b hb hbG).le
    have hfy := hull_nonneg_form X F f (fun b hb => hfn b (hFS.1 hb)) y hyF
    rw [show y = u • X a + v • X p from rfl, affine_combo f _ _ _ _ huv, hfa, mul_zero, zero_add] at hfy
    have hfp : 0 ≤ f (X p) := nonneg_of_mul_nonneg_right hfy hv
    obtain ⟨q, hqS, hqG⟩ := supporting_extra_label X hc hG
    have hfne : f ≠ 0 := by
      intro he
      have := hfpos q hqS hqG
      rw [he] at this
      exact (lt_irrefl 0) this
    have hz := gp_zero_labels X hgp hG.2.1 f hfne hf
    apply lt_of_le_of_ne hfp
    intro he
    apply hpS
    apply hG.1
    rw [← hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩

lemma stacking_of_simplex_child (X : Config n k) (hgp : GeneralPosition X)
    {C F : Finset (Fin n)} {inh K : Finset (Finset (Fin n))} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hw : SplitWitness X C inh F g) (hs : SeparatingIn X C F)
    (hc : (childPts X C F g).card = k + 1)
    (hstack : Stacking X (childPts X C F (-g)) K) : ∃ K', Stacking X C K' := by
  classical
  obtain ⟨p,hp,hpg⟩ := hw.2.2.2.1
  have hpF : p ∉ F := fun hh => hpg.ne' (hw.2.2.1 p hh)
  have hpos : childPts X C F g = insert p F := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hpg⟩)) Finset.subset_union_right
    · rw [hc, Finset.card_insert_of_notMem hpF, hw.2.1]
  have hpneg : p ∉ childPts X C F (-g) := by
    intro hh
    have := ((childPts_mem_iff X hgp (splitWitness_neg X hw) p).mp hh).2
    change 0 ≤ -g (X p) at this
    linarith
  have hC : C = insert p (childPts X C F (-g)) := by
    apply Finset.Subset.antisymm
    · intro a ha
      by_cases hg : 0 ≤ g (X a)
      · have hm := (childPts_mem_iff X hgp hw a).mpr ⟨ha,hg⟩
        rw [hpos] at hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
      · exact Finset.mem_insert_of_mem ((childPts_mem_iff X hgp (splitWitness_neg X hw) a).mpr
          ⟨ha, by change 0 ≤ -g (X a); linarith⟩)
    · exact Finset.insert_subset hp (childPts_subset X (splitWitness_neg X hw))
  rw [hC]
  exact ⟨_, Stacking.stack hstack hpneg (separator_cap_beyond X hgp hw hs hp hpg)⟩

end Laminar
