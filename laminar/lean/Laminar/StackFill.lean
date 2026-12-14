/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackGeometry
import Laminar.FillFixtureProofs
import Laminar.FillCriterion

noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma beyond_cut (X : Config n k) (hgp : GeneralPosition X)
    {S F : Finset (Fin n)} {p : Fin n} (hc : k + 1 ≤ S.card)
    (hp : p ∉ S) (hb : BeyondOnly X S F p) :
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ,
      SplitWitness X (insert p S) ∅ F g ∧
      childPts X (insert p S) F g = S ∧
      childPts X (insert p S) F (-g) = insert p F ∧
      convexHull ℝ (X '' (↑(insert p S) : Set (Fin n))) ∩ {y | g y = 0} =
        convexHull ℝ (X '' (F : Set (Fin n))) := by
  classical
  obtain ⟨g, hg, hpos⟩ := hb.1.2.2
  obtain ⟨q, hqS, hqF⟩ := supporting_extra_label X hc hb.1
  have hneg := hb.2.1 g hg hpos
  have hpF : p ∉ F := fun h => hp (hb.1.1 h)
  have hnon : ∀ a ∈ S, 0 ≤ g (X a) := by
    intro a ha
    by_cases haF : a ∈ F
    · exact (hg a haF).ge
    · exact (hpos a ha haF).le
  refine ⟨g, ⟨hb.1.1.trans (Finset.subset_insert _ _), hb.1.2.1, hg,
    ⟨q, Finset.mem_insert_of_mem hqS, hpos q hqS hqF⟩,
    ⟨p, Finset.mem_insert_self _ _, hneg⟩, by
      intro G hG; exact False.elim (Finset.notMem_empty _ hG)⟩, ?_, ?_, beyond_section X hgp hc hb g hg hpos⟩
  · ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨ha, hga⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · linarith
        · exact ha
      · exact hb.1.1 ha
    · intro ha
      by_cases haF : a ∈ F
      · exact Finset.mem_union_right _ haF
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem ha, hpos a ha haF⟩)
  · ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨ha, hga⟩ := Finset.mem_filter.mp ha
        change 0 < -g (X a) at hga
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_insert_self _ _
        · have := hnon a ha; linarith
      · exact Finset.mem_insert_of_mem ha
    · intro ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_self _ _, neg_pos.mpr hneg⟩)
      · exact Finset.mem_union_right _ ha

lemma stacking_fill_cell (X : Config n k) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : Stacking X S K)
    (inh : Finset (Finset (Fin n))) (hr : Reached X S inh) :
    ∃ Sp, Tiling X S inh K Sp ∧ Fills X S K := by
  classical
  induction h generalizing inh with
  | simplex hc =>
    exact ⟨∅, Tiling.leaf (terminal_of_card_le X inh (by omega)), fills_leaf X _⟩
  | @stack S F K p h hp hb ih =>
    obtain ⟨g, hw, hleft, hright, hsec⟩ := beyond_cut X hgp (stacking_card_lower X h) hp hb
    have hw' : SplitWitness X (insert p S) inh F g :=
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
        fun G hG => section_avoids_supporting X hgp hw hsec (reached_inherited_supporting X hr G hG)⟩
    obtain ⟨Sp, ht, hf⟩ := ih (childInh X (insert p S) inh F g) (by
      simpa only [hleft] using Reached.split hr hw')
    have htleft : Tiling X (childPts X (insert p S) F g) (childInh X (insert p S) inh F g) K Sp :=
      hleft.symm ▸ ht
    have htright := Tiling.leaf (terminal_of_card_le X (C := childPts X (insert p S) F (-g)) (childInh X (insert p S) inh F (-g))
      (by rw [hright, Finset.card_insert_of_notMem (fun hh => hp (hb.1.1 hh)), hb.1.2.1]))
    refine ⟨insert F (Sp ∪ ∅), ?_, ?_⟩
    · have hh := Tiling.split hw' htleft htright
      simpa [hright, Finset.union_comm] using hh
    · have hcov := (section_iff_cover X hw).mp hsec
      rw [hleft, hright] at hcov
      simpa [Finset.union_comm] using fills_union X hf (fills_leaf X (insert p F)) hcov

theorem stacking_fill (X : Config n k) (hgp : GeneralPosition X) {K : Finset (Finset (Fin n))}
    (h : Stacking X Finset.univ K) :
    ∃ Sp : Finset (Finset (Fin n)), Tiling X Finset.univ ∅ K Sp ∧ Fills X Finset.univ K := by
  exact stacking_fill_cell X hgp h ∅ Reached.root

theorem fill_eq_stacking (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X)
    {K T Sp : Finset (Finset (Fin n))} (h : Stacking X Finset.univ K) (ht : Tiling X Finset.univ ∅ T Sp)
    (hf : Fills X Finset.univ T) : T = K := by
  obtain ⟨Sp', ht', hf'⟩ := stacking_fill X hgp h
  exact fill_unique X hk hgp ht hf ht' hf'

end Laminar
