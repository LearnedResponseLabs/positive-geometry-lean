/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistNecessity
import Laminar.ColourThinCounting

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

lemma coexist_balanced_values {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) (s : Bool) : ∃ i, c i = s := by
  obtain ⟨T, hT⟩ := hK.nonempty
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (show 0 < (T.filter fun i => c i = s).card by rw [hc.filter_card hK s hT]; omega)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

lemma coexist_ne_not_symm {c d : Fin n → Bool} (h : c ≠ fun i => !d i) : d ≠ fun i => !c i := by
  intro he
  apply h
  funext i
  rw [congrFun he i]
  simp

lemma coexist_xor_apart {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) (d : Fin n → Bool) :
    (fun i => d i ^^ c i) ≠ d ∧ (fun i => d i ^^ c i) ≠ (fun i => !d i) := by
  obtain ⟨i, hi⟩ := coexist_balanced_values hK hc true
  obtain ⟨j, hj⟩ := coexist_balanced_values hK hc false
  constructor
  · intro he
    have hh := congrFun he i
    cases hd : d i <;> simp [hd, hi] at hh
  · intro he
    have hh := congrFun he j
    cases hd : d j <;> simp [hd, hj] at hh

lemma coexist_xor_cancel (c d : Fin n → Bool) : (fun i => c i ^^ (c i ^^ d i)) = d := by
  funext i
  cases c i <;> cases d i <;> rfl

def coexistOthers (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Finset (Fin n → Bool) :=
  ((colourings Finset.univ K).erase c).erase (fun i => !c i)

lemma coexist_mem_others {K : Finset (Finset (Fin n))} {c d : Fin n → Bool} :
    d ∈ coexistOthers K c ↔ Balanced K d ∧ d ≠ c ∧ d ≠ (fun i => !c i) := by
  simp only [coexistOthers, Finset.mem_erase, mem_colourings]
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]
  tauto

lemma coexist_others_card {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c : Fin n → Bool} (hc : Balanced K c) : (coexistOthers K c).card = 4 := by
  obtain ⟨i, _⟩ := coexist_balanced_values hK hc true
  have hm : c ∈ colourings Finset.univ K := mem_colourings.mpr ⟨hc, by simp⟩
  have hmn : (fun i => !c i) ∈ (colourings Finset.univ K).erase c :=
    Finset.mem_erase.mpr ⟨(colour_ne_not i c).symm,
      mem_colourings.mpr ⟨balanced_not hK hc, by simp⟩⟩
  rw [coexistOthers, Finset.card_erase_of_mem hmn, Finset.card_erase_of_mem hm, hK.colourings_card]

theorem twoSections_iff_exists_thin {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K) :
    TwoSections K ↔ ∃ c, Balanced K c ∧ Thin K c := by
  constructor
  · rintro ⟨X, hX, c₁, c₂, h₁, h₂, hne, hne', hs₁, hs₂⟩
    exact ⟨_, balanced_xor hK h₁ h₂ hne hne',
      (exists_realization_separable_pair_iff hK h₁ h₂ hne hne').mp ⟨X, hX, hs₁, hs₂⟩⟩
  · rintro ⟨c, hc, ht⟩
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (coexistOthers K c).card by
      rw [coexist_others_card hK hc]; omega)
    obtain ⟨hd, hdc, hdn⟩ := coexist_mem_others.mp hd
    have hb := balanced_xor hK hd hc hdc.symm (coexist_ne_not_symm hdn)
    obtain ⟨hne, hne'⟩ := coexist_xor_apart hK hc d
    obtain ⟨X, hX, hs₁, hs₂⟩ := (exists_realization_separable_pair_iff hK hd hb hne hne').mpr
      (by simpa only [coexist_xor_cancel] using ht)
    exact ⟨X, hX, d, (fun i => d i ^^ c i), hd, hb, hne, hne', hs₁, hs₂⟩

end Laminar
