/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourExtend

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma colourings_tile_card (T : Finset (Fin n)) : (colourings T {T}).card = T.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  symm
  apply Finset.card_bij (fun A _ x => decide (x ∈ A))
  · intro A hA
    obtain ⟨hAT, hAc⟩ := Finset.mem_powersetCard.mp hA
    refine mem_colourings.mpr ⟨?_, ?_⟩
    · intro U hU
      have hUT : U = T := Finset.mem_singleton.mp hU
      subst U
      have he : (T.filter fun x => decide (x ∈ A) = true) = A := by
        ext x
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun hx => ⟨hAT hx, hx⟩⟩
      rw [he, hAc]
    · intro x hx
      simp [show x ∉ A from fun hm => hx (hAT hm)]
  · intro A hA B hB he
    ext x
    have := congrFun he x
    simpa using this
  · intro c hc
    obtain ⟨hb, hs⟩ := mem_colourings.mp hc
    let A := T.filter fun x => c x = true
    have hA : A ∈ T.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ _, hb T (Finset.mem_singleton_self _)⟩
    refine ⟨A, hA, ?_⟩
    funext x
    by_cases hx : x ∈ T
    · simp only [A, Finset.mem_filter, hx, true_and]
      simp
    · simp [A, hx, hs x hx]

lemma TetStack.colourings_card {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : (colourings S K).card = 6 := by
  induction h with
  | tile hc => rw [colourings_tile_card, hc]; decide
  | @stack S F K p h hp hF hu ih =>
    obtain ⟨U, ⟨hU, hFU⟩, _⟩ := hu
    rw [colourings_stack_card h hp hF ⟨U, hU, hFU⟩, ih]

theorem balanced_ncard {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) :
    {c : Fin n → Bool | Balanced K c}.ncard = 6 := by
  have he : {c : Fin n → Bool | Balanced K c} = ↑(colourings Finset.univ K) := by
    ext c
    simp
  rw [he, Set.ncard_coe_finset, h.colourings_card]

end Laminar
