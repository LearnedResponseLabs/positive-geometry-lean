/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistTwoSections

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

def coexistPairs (K : Finset (Finset (Fin n))) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.filter fun p => Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
    p.2 ≠ (fun i => !p.1 i) ∧ Thin K (fun i => p.1 i ^^ p.2 i)

/-- Every labelled thin colouring has exactly four ordered pairs with that XOR. -/
lemma coexistPairs_card {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    (coexistPairs K).card = 4 * (thinColourings K).card := by
  let D := (thinColourings K).sigma (coexistOthers K)
  have hcard : D.card = (coexistPairs K).card := by
    apply Finset.card_bij (fun p _ => (p.2, fun i => p.2 i ^^ p.1 i))
    · intro p hp
      obtain ⟨hc, hd⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hc, ht⟩ := mem_thinColourings.mp hc
      obtain ⟨hd, hdc, hdn⟩ := coexist_mem_others.mp hd
      obtain ⟨hne, hne'⟩ := coexist_xor_apart hK hc p.2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hd,
        balanced_xor hK hd hc hdc.symm (coexist_ne_not_symm hdn), hne, hne', ?_⟩
      simpa only [coexist_xor_cancel] using ht
    · intro p hp q hq he
      have hd : p.2 = q.2 := congrArg Prod.fst he
      have hc : p.1 = q.1 := by
        funext i
        have hh := congrFun (congrArg Prod.snd he) i
        change (p.2 i ^^ p.1 i) = (q.2 i ^^ q.1 i) at hh
        rw [congrFun hd i] at hh
        cases hv : q.2 i <;> simpa [hv] using hh
      exact Sigma.ext hc (heq_of_eq hd)
    · intro p hp
      obtain ⟨h₁, h₂, hne, hne', ht⟩ := (Finset.mem_filter.mp hp).2
      have hc := balanced_xor hK h₁ h₂ hne hne'
      obtain ⟨hxne, hxnot⟩ := coexist_xor_apart hK h₂ p.1
      refine ⟨⟨(fun i => p.1 i ^^ p.2 i), p.1⟩, ?_, ?_⟩
      · exact Finset.mem_sigma.mpr ⟨mem_thinColourings.mpr ⟨hc, ht⟩,
          coexist_mem_others.mpr ⟨h₁, hxne.symm, coexist_ne_not_symm hxnot⟩⟩
      · exact Prod.ext rfl (coexist_xor_cancel p.1 p.2)
  rw [← hcard]
  dsimp only [D]
  rw [Finset.card_sigma]
  calc
    ∑ c ∈ thinColourings K, (coexistOthers K c).card = ∑ _c ∈ thinColourings K, 4 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact coexist_others_card hK (mem_thinColourings.mp hc).1
    _ = 4 * (thinColourings K).card := by simp [Nat.mul_comm]

theorem separable_pairs_ncard (hn : 6 ≤ n) {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) :
    ((∃ a b, IsSpine K a b) →
        {p : (Fin n → Bool) × (Fin n → Bool) | Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
          p.2 ≠ (fun i => !p.1 i) ∧ ∃ X : Config n 3, Realizes X K ∧ Separable X p.1 ∧ Separable X p.2}.ncard = 16) ∧
      ((¬ ∃ a b, IsSpine K a b) →
        {p : (Fin n → Bool) × (Fin n → Bool) | Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
          p.2 ≠ (fun i => !p.1 i) ∧ ∃ X : Config n 3, Realizes X K ∧ Separable X p.1 ∧ Separable X p.2}.ncard = 8) := by
  have he : {p : (Fin n → Bool) × (Fin n → Bool) | Balanced K p.1 ∧ Balanced K p.2 ∧ p.2 ≠ p.1 ∧
      p.2 ≠ (fun i => !p.1 i) ∧ ∃ X : Config n 3, Realizes X K ∧ Separable X p.1 ∧ Separable X p.2} =
      (coexistPairs K : Set ((Fin n → Bool) × (Fin n → Bool))) := by
    ext p
    constructor
    · rintro ⟨h₁, h₂, hne, hne', hs⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, hne, hne',
        (exists_realization_separable_pair_iff hK h₁ h₂ hne hne').mp hs⟩
    · intro hp
      obtain ⟨h₁, h₂, hne, hne', ht⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨h₁, h₂, hne, hne', (exists_realization_separable_pair_iff hK h₁ h₂ hne hne').mpr ht⟩
  rw [he, Set.ncard_coe_finset, coexistPairs_card hK]
  have htset : {c : Fin n → Bool | Balanced K c ∧ Thin K c} = (thinColourings K : Set (Fin n → Bool)) := by
    ext c
    exact mem_thinColourings.symm
  have hcounts := thin_ncard hn hK hthin
  rw [htset, Set.ncard_coe_finset] at hcounts
  constructor
  · intro hs
    rw [hcounts.1 hs]
  · intro hs
    rw [hcounts.2 hs]

end Laminar
