/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenCoreTerminal
import Laminar.StackFill
noncomputable section
open Classical
namespace Laminar
variable {n k : ℕ}

lemma frozen_capping_subset (X : Config n k) {C S : Finset (Fin n)}
    {caps : Finset (Finset (Fin n))} (hc : Capping X C S caps) : C ⊆ S := by
  induction hc with
  | core => exact Finset.Subset.refl _
  | cap _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

lemma frozen_beyond_card (X : Config n k) {S F : Finset (Fin n)} {p : Fin n}
    (hb : BeyondOnly X S F p) : k + 1 ≤ S.card := by
  by_contra hn
  have he : F = S := Finset.eq_of_subset_of_card_le hb.1.1 (by have := hb.1.2.1; omega)
  have hh := hb.2.1 0 (by simp) (by intro c hc hF; exact False.elim (hF (he.symm ▸ hc)))
  exact (lt_irrefl (0 : ℝ)) hh

lemma frozen_capping_small (X : Config n k) {C S : Finset (Fin n)}
    {caps : Finset (Finset (Fin n))} (hc : Capping X C S caps) (hC : C.card < k + 1) :
    S = C ∧ caps = ∅ := by
  induction hc with
  | core => exact ⟨rfl, rfl⟩
  | cap _ _ _ hb ih =>
    have hh := frozen_beyond_card X hb
    rw [ih.1] at hh
    omega

lemma frozen_capping_fill_cell (X : Config n k) (hk : 2 ≤ k) (hgp : GeneralPosition X)
    {C S : Finset (Fin n)} {caps : Finset (Finset (Fin n))}
    (hc : Capping X C S caps) (hC : k + 1 ≤ C.card)
    (hsep : ∀ τ, ¬ SeparatingIn X C τ)
    (inh : Finset (Finset (Fin n)))
    (hinh : ∀ F ∈ inh, F ⊆ C ∧ SupportingIn X S F)
    (hedge : ∀ a b, CoreEdge X C a b →
      (∃ F ∈ inh, a ∈ F ∧ b ∈ F) ∨ (∃ t ∈ caps, a ∈ t ∧ b ∈ t)) :
    ∃ Sp, Tiling X S inh (insert C caps) Sp ∧ Fills X S (insert C caps) := by
  induction hc generalizing inh with
  | core =>
    have ht : Terminal X C inh := frozen_core_terminal X hk hgp hsep (by
      intro a b hab
      rcases hedge a b hab with h | ⟨t, ht, _⟩
      · exact h
      · exact False.elim (Finset.notMem_empty _ ht))
    exact ⟨∅, by simpa using Tiling.leaf ht, by simpa using fills_leaf X C⟩
  | @cap S F caps p hc hp hFC hb ih =>
    have hCS := frozen_capping_subset X hc
    obtain ⟨g, hw, hleft, hright, hsec⟩ := beyond_cut X hgp
      (hC.trans (Finset.card_le_card hCS)) hp hb
    have hw' : SplitWitness X (insert p S) inh F g :=
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
        fun G hG => section_avoids_supporting X hgp hw hsec (hinh G hG).2⟩
    have hi : childInh X (insert p S) inh F g = insert F inh := by
      simp only [childInh, hleft]
      congr 1
      apply Finset.filter_eq_self.mpr
      intro G hG
      exact (hinh G hG).1.trans hCS
    have hin : ∀ G ∈ insert F inh, G ⊆ C ∧ SupportingIn X S G := by
      intro G hG
      rcases Finset.mem_insert.mp hG with rfl | hG
      · exact ⟨hFC, hb.1⟩
      · obtain ⟨hGC, hGS, hcard, f, hf, hfp⟩ := hinh G hG
        exact ⟨hGC, hGC.trans hCS, hcard, f, hf,
          fun a ha hna => hfp a (Finset.mem_insert_of_mem ha) hna⟩
    have he : ∀ a b, CoreEdge X C a b →
        (∃ G ∈ insert F inh, a ∈ G ∧ b ∈ G) ∨ (∃ t ∈ caps, a ∈ t ∧ b ∈ t) := by
      intro a b hab
      rcases hedge a b hab with ⟨G, hG, ha, hb⟩ | ⟨t, ht, ha, hb⟩
      · exact Or.inl ⟨G, Finset.mem_insert_of_mem hG, ha, hb⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · have hap : a ≠ p := by intro he; subst a; exact hp (hCS hab.1)
          have hbp : b ≠ p := by intro he; subst b; exact hp (hCS hab.2.1)
          exact Or.inl ⟨F, Finset.mem_insert_self _ _,
            (Finset.mem_insert.mp ha).resolve_left hap,
            (Finset.mem_insert.mp hb).resolve_left hbp⟩
        · exact Or.inr ⟨t, ht, ha, hb⟩
    obtain ⟨Sp, ht, hf⟩ := ih (insert F inh) hin he
    have htleft : Tiling X (childPts X (insert p S) F g)
        (childInh X (insert p S) inh F g) (insert C caps) Sp := by rwa [hleft, hi]
    have htright := Tiling.leaf (terminal_of_card_le X
      (C := childPts X (insert p S) F (-g)) (childInh X (insert p S) inh F (-g))
      (by rw [hright, Finset.card_insert_of_notMem (fun hh => hp (hb.1.1 hh)), hb.1.2.1]))
    refine ⟨insert F (Sp ∪ ∅), ?_, ?_⟩
    · have hh := Tiling.split hw' htleft htright
      simpa [hright, Finset.union_comm, Finset.insert_comm] using hh
    · have hcov := (section_iff_cover X hw).mp hsec
      rw [hleft, hright] at hcov
      simpa [Finset.union_comm, Finset.insert_comm] using
        fills_union X hf (fills_leaf X (insert p F)) hcov

theorem capping_fill (X : Config n k) (hk : 3 ≤ k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {caps : Finset (Finset (Fin n))} (hcap : Capping X C Finset.univ caps)
    (hsep : ∀ τ : Finset (Fin n), ¬ SeparatingIn X C τ)
    (hedge : ∀ a b : Fin n, CoreEdge X C a b → ∃ t ∈ caps, a ∈ t ∧ b ∈ t) :
    ∃ Sp : Finset (Finset (Fin n)),
      Tiling X Finset.univ ∅ (insert C caps) Sp ∧ Fills X Finset.univ (insert C caps) := by
  by_cases hC : k + 1 ≤ C.card
  · exact frozen_capping_fill_cell X (by omega) hgp hcap hC hsep ∅
      (by simp) (fun a b hab => Or.inr (hedge a b hab))
  · obtain ⟨he, rfl⟩ := frozen_capping_small X hcap (by omega)
    subst C
    exact ⟨∅, by simpa using Tiling.leaf (terminal_of_card_le X ∅ (by omega)),
      by simpa using fills_leaf X Finset.univ⟩

end Laminar
