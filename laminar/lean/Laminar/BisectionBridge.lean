/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionRelabel
import Laminar.CellFrozen
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma facet_eq_complement_pair {F : Finset (Fin (k+2))} (hF : F.card = k)
    {i j : Fin (k+2)} (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) :
    F = Finset.univ \ {i,j} := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
    exact ⟨fun he => hi (he ▸ ha), fun he => hj (he ▸ ha)⟩
  · rw [card_others hij, hF]

lemma supportingIn_supporting (X : Config (k+2) k) (hgp : GeneralPosition X)
    {F : Finset (Fin (k+2))} (hF : SupportingIn X Finset.univ F) : Supporting X F := by
  classical
  obtain ⟨_, hc, g, hz, hp⟩ := hF
  refine ⟨hc, ?_⟩
  intro i j hij hi hj
  have he := facet_eq_complement_pair hc hij hi hj
  obtain ⟨r, hr⟩ := form_multiple_side X hgp hij g (by
    intro m hmi hmj
    apply hz m
    rw [he]
    simp [hmi, hmj])
  have hpi := hp i (Finset.mem_univ _) hi
  have hpj := hp j (Finset.mem_univ _) hj
  rw [hr] at hpi hpj
  rcases mul_pos_iff.mp hpi with h | h <;> rcases mul_pos_iff.mp hpj with h' | h'
  · exact mul_pos h.2 h'.2
  · linarith [h.1, h'.1]
  · linarith [h.1, h'.1]
  · exact mul_pos_of_neg_of_neg h.2 h'.2

theorem reached_cell_supporting (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    ∀ Fs ∈ cellInh C hC inh, Supporting (cellConfig X C hC) Fs := by
  classical
  intro Fs hFs
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hFs
  obtain ⟨hs, hc, g, hz, hp⟩ := reached_inherited_supporting X hr F hF
  apply supportingIn_supporting _ (cellConfig_gp X hgp C hC)
  change SupportingIn (cellConfig X C hC) Finset.univ (cellPull C hC F)
  refine ⟨Finset.subset_univ _, (cellPull_card C hC F hs).trans hc, g, ?_, ?_⟩
  · intro i hi
    exact hz _ (Finset.mem_filter.mp hi).2
  · intro i _ hi
    apply hp _ (C.orderEmbOfFin_mem hC i)
    simpa only [cellPull, Finset.mem_filter, Finset.mem_univ, true_and] using hi

lemma terminal_univ_iff_frozen (X : Config (k+2) k) (hgp : GeneralPosition X)
    (inh : Finset (Finset (Fin (k+2)))) : Terminal X Finset.univ inh ↔ Frozen X inh := by
  classical
  constructor
  · intro ht i j hij hs
    by_contra! hn
    obtain ⟨f, hf⟩ := sideForm_affineMap X hij
    apply ht (Finset.univ \ {i,j})
    refine ⟨f, Finset.subset_univ _, card_others hij, ?_, ?_, ?_, ?_⟩
    · intro m hm
      have hm' : m ≠ i ∧ m ≠ j := by simpa using hm
      rw [hf]
      exact sideForm_other_label X hij hm'.1 hm'.2
    · rcases mul_neg_iff.mp hs with h | h
      · exact ⟨i, Finset.mem_univ _, by rw [hf]; exact h.1⟩
      · exact ⟨j, Finset.mem_univ _, by rw [hf]; exact h.2⟩
    · rcases mul_neg_iff.mp hs with h | h
      · exact ⟨j, Finset.mem_univ _, by rw [hf]; exact h.2⟩
      · exact ⟨i, Finset.mem_univ _, by rw [hf]; exact h.1⟩
    · intro F hF y hy
      rw [hf]
      exact hn F hF y hy
  · intro hf τ ⟨g, hw⟩
    obtain ⟨i, _, hi⟩ := hw.2.2.2.1
    obtain ⟨j, _, hj⟩ := hw.2.2.2.2.1
    have hij : i ≠ j := by intro he; subst j; linarith
    have hiτ : i ∉ τ := fun h => (ne_of_gt hi) (hw.2.2.1 i h)
    have hjτ : j ∉ τ := fun h => (ne_of_lt hj) (hw.2.2.1 j h)
    have he := facet_eq_complement_pair hw.2.1 hij hiτ hjτ
    obtain ⟨r, hr⟩ := form_multiple_side X hgp hij g (by
      intro m hmi hmj
      apply hw.2.2.1 m
      rw [he]; simp [hmi, hmj])
    have hs : SplitPair X hij := by
      rw [hr] at hi hj
      rcases mul_pos_iff.mp hi with h | h <;> rcases mul_neg_iff.mp hj with h' | h'
      · exact mul_neg_of_pos_of_neg h.2 h'.2
      · linarith [h.1, h'.1]
      · linarith [h.1, h'.1]
      · exact mul_neg_of_neg_of_pos h.2 h'.2
    obtain ⟨F, hF, hcut⟩ := hf i j hij hs
    apply hcut
    intro y hy hyz
    apply hw.2.2.2.2.2 F hF y hy
    rw [hr, hyz, mul_zero]

theorem reached_terminal_iff_frozen (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    Terminal X C inh ↔ Frozen (cellConfig X C hC) (cellInh C hC inh) := by
  exact (terminal_cell_iff X C hC inh (fun F hF => (reached_inherited_supporting X hr F hF).1)).trans
    (terminal_univ_iff_frozen _ (cellConfig_gp X hgp C hC) _)

theorem reached_terminal_iff (X : Config n k) (hgp : GeneralPosition X) {C : Finset (Fin n)}
    {inh : Finset (Finset (Fin n))} (hr : Reached X C inh) (hC : C.card = k + 2) :
    Terminal X C inh ↔
      ((posSide (cellConfig X C hC)).card ≤ 1 ∨
          3 ≤ (touched (posSide (cellConfig X C hC)) (cellInh C hC inh)).card) ∧
        ((negSide (cellConfig X C hC)).card ≤ 1 ∨
          3 ≤ (touched (negSide (cellConfig X C hC)) (cellInh C hC inh)).card) := by
  exact (reached_terminal_iff_frozen X hgp hr hC).trans
    (frozen_iff _ (cellConfig_gp X hgp C hC) _ (reached_cell_supporting X hgp hr hC))
end Laminar
