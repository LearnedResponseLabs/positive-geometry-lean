/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistIncident
import Laminar.CoexistSix
import Laminar.CoexistSufficiency

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- Necessity, using the entire incident book as a growth prefix. The accepted
large-fill blocking lemma includes its six-point base case. -/
theorem thin_of_realization_separable_pair {K : Finset (Finset (Fin n))}
    (hK : TetStack Finset.univ K) {c₁ c₂ : Fin n → Bool}
    (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁) (hne' : c₂ ≠ fun i => !c₁ i)
    {X : Config n 3} (hX : Realizes X K) (hs₁ : Separable X c₁) (hs₂ : Separable X c₂) :
    Thin K fun i => c₁ i ^^ c₂ i := by
  classical
  have h₃ := balanced_xor hK h₁ h₂ hne hne'
  intro a b hab hmono
  by_contra! hlarge
  obtain ⟨T, hT⟩ := Finset.card_pos.mp
    (show 0 < (K.filter fun T => a ∈ T ∧ b ∈ T).card by omega)
  obtain ⟨hTK, haT, hbT⟩ := Finset.mem_filter.mp hT
  obtain ⟨A, hA, g⟩ := coexist_incident_prefix hK ⟨T, hTK, haT, hbT⟩
  have hsA := g.coexist_restrict hA X hX.1 hX.2
  have hAc : 6 ≤ A.card := by
    have hh := hA.card
    omega
  have hb₁ : Balanced (K.filter fun T => a ∈ T ∧ b ∈ T) c₁ :=
    fun T hT => h₁ T (Finset.mem_filter.mp hT).1
  have hb₂ : Balanced (K.filter fun T => a ∈ T ∧ b ∈ T) c₂ :=
    fun T hT => h₂ T (Finset.mem_filter.mp hT).1
  have hb₃ : Balanced (K.filter fun T => a ∈ T ∧ b ∈ T) (fun i => c₁ i ^^ c₂ i) :=
    fun T hT => h₃ T (Finset.mem_filter.mp hT).1
  have hsp : IsSpine (K.filter fun T => a ∈ T ∧ b ∈ T) a b :=
    ⟨hab, fun T hT => (Finset.mem_filter.mp hT).2⟩
  have hs₃ := coexist_spine_separableOn X hX.1 hsA hsp hb₃ hmono
  obtain ⟨f₁, hf₁⟩ := (separable_iff_strictlySeparates X c₁).mp hs₁
  obtain ⟨f₂, hf₂⟩ := (separable_iff_strictlySeparates X c₂).mp hs₂
  have hall := coexist_all_separableOn hA hb₁ hb₂ hb₃
    (show SeparableOn X A c₁ from ⟨f₁, fun i _ => hf₁ i⟩)
    (show SeparableOn X A c₂ from ⟨f₂, fun i _ => hf₂ i⟩) hs₃
  obtain ⟨d, hd, hblock⟩ := section_large_blocked X hX.1 hsA hAc
  exact hblock (hall d hd)

theorem exists_realization_separable_pair_iff {K : Finset (Finset (Fin n))} (hK : TetStack Finset.univ K)
    {c₁ c₂ : Fin n → Bool} (h₁ : Balanced K c₁) (h₂ : Balanced K c₂) (hne : c₂ ≠ c₁)
    (hne' : c₂ ≠ fun i => !c₁ i) :
    (∃ X : Config n 3, Realizes X K ∧ Separable X c₁ ∧ Separable X c₂) ↔ Thin K fun i => c₁ i ^^ c₂ i := by
  constructor
  · rintro ⟨X, hX, hs₁, hs₂⟩
    exact thin_of_realization_separable_pair hK h₁ h₂ hne hne' hX hs₁ hs₂
  · exact exists_realization_separable_pair_of_thin hK h₁ h₂ hne hne'

end Laminar
