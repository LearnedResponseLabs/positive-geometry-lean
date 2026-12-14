/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistColour
import Laminar.SectionSix
import Laminar.SectionStack

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

set_option maxHeartbeats 2000000 in
lemma coexist_tile_six_cases {T : Finset (Fin n)} (hT : T.card = 4)
    {c₁ c₂ d : Fin n → Bool}
    (h₁ : (T.filter fun i => c₁ i = true).card = 2)
    (h₂ : (T.filter fun i => c₂ i = true).card = 2)
    (h₃ : (T.filter fun i => (c₁ i ^^ c₂ i) = true).card = 2)
    (hd : (T.filter fun i => d i = true).card = 2) :
    (∀ i ∈ T, d i = c₁ i) ∨ (∀ i ∈ T, d i = !c₁ i) ∨
      (∀ i ∈ T, d i = c₂ i) ∨ (∀ i ∈ T, d i = !c₂ i) ∨
      (∀ i ∈ T, d i = (c₁ i ^^ c₂ i)) ∨ (∀ i ∈ T, d i = !(c₁ i ^^ c₂ i)) := by
  obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := Finset.card_eq_four.mp hT
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp]
  cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h1c : c₁ c <;> cases h1e : c₁ e <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]
  all_goals
    cases h2a : c₂ a <;> cases h2b : c₂ b <;> cases h2c : c₂ c <;> cases h2e : c₂ e <;>
      simp_all
  all_goals
    cases hda : d a <;> cases hdb : d b <;> cases hdc : d c <;> cases hde : d e <;> simp_all

lemma coexist_six_cases {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hK : TetStack S K)
    {c₁ c₂ d : Fin n → Bool} (h₁ : Balanced K c₁) (h₂ : Balanced K c₂)
    (h₃ : Balanced K fun i => c₁ i ^^ c₂ i) (hd : Balanced K d) :
    (∀ i ∈ S, d i = c₁ i) ∨ (∀ i ∈ S, d i = !c₁ i) ∨
      (∀ i ∈ S, d i = c₂ i) ∨ (∀ i ∈ S, d i = !c₂ i) ∨
      (∀ i ∈ S, d i = (c₁ i ^^ c₂ i)) ∨ (∀ i ∈ S, d i = !(c₁ i ^^ c₂ i)) := by
  obtain ⟨T, hT⟩ := hK.nonempty
  rcases coexist_tile_six_cases (hK.tile_card T hT) (h₁ T hT) (h₂ T hT) (h₃ T hT) (hd T hT)
    with he | he | he | he | he | he
  · exact Or.inl (hK.colour_determined hd h₁ hT he)
  · exact Or.inr (Or.inl (hK.colour_determined hd (balanced_not hK h₁) hT he))
  · exact Or.inr (Or.inr (Or.inl (hK.colour_determined hd h₂ hT he)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hK.colour_determined hd (balanced_not hK h₂) hT he))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hK.colour_determined hd h₃ hT he)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hK.colour_determined hd (balanced_not hK h₃) hT he)))))

lemma coexist_separableOn_congr {X : Config n 3} {S : Finset (Fin n)} {c d : Fin n → Bool}
    (hs : SeparableOn X S c) (he : ∀ i ∈ S, c i = d i) : SeparableOn X S d := by
  obtain ⟨g, hg⟩ := hs
  refine ⟨g, ?_⟩
  intro i hi
  rw [← he i hi]
  exact hg i hi

lemma coexist_separableOn_not {X : Config n 3} {S : Finset (Fin n)} {c : Fin n → Bool}
    (hs : SeparableOn X S c) : SeparableOn X S (fun i => !c i) := by
  obtain ⟨g, hg⟩ := hs
  refine ⟨-g, ?_⟩
  intro i hi
  constructor
  · intro he
    change 0 < -g (X i)
    exact neg_pos.mpr ((hg i hi).2 (by simpa using he))
  · intro he
    change -g (X i) < 0
    exact neg_neg_of_pos ((hg i hi).1 (by simpa using he))

lemma coexist_all_separableOn {X : Config n 3} {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (hK : TetStack S K) {c₁ c₂ : Fin n → Bool} (h₁ : Balanced K c₁) (h₂ : Balanced K c₂)
    (h₃ : Balanced K fun i => c₁ i ^^ c₂ i)
    (hs₁ : SeparableOn X S c₁) (hs₂ : SeparableOn X S c₂)
    (hs₃ : SeparableOn X S fun i => c₁ i ^^ c₂ i) :
    ∀ d, Balanced K d → SeparableOn X S d := by
  intro d hd
  rcases coexist_six_cases hK h₁ h₂ h₃ hd with he | he | he | he | he | he
  · exact coexist_separableOn_congr hs₁ (fun i hi => (he i hi).symm)
  · exact coexist_separableOn_congr (coexist_separableOn_not hs₁) (fun i hi => (he i hi).symm)
  · exact coexist_separableOn_congr hs₂ (fun i hi => (he i hi).symm)
  · exact coexist_separableOn_congr (coexist_separableOn_not hs₂) (fun i hi => (he i hi).symm)
  · exact coexist_separableOn_congr hs₃ (fun i hi => (he i hi).symm)
  · exact coexist_separableOn_congr (coexist_separableOn_not hs₃) (fun i hi => (he i hi).symm)

/-- The balanced colouring constant on a spine separates on the label subset. -/
lemma coexist_spine_separableOn (X : Config n 3) (hgp : GeneralPosition X)
    {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (hs : Stacking X S K)
    {a b : Fin n} (hsp : IsSpine K a b) {c : Fin n → Bool}
    (hc : Balanced K c) (hcab : c a = c b) : SeparableOn X S c := by
  have hK := tetStack_of_stacking X hgp hs
  have hclass : ∀ i ∈ S, c i = c a ↔ i ∈ ({a,b} : Finset (Fin n)) := by
    intro i hi
    obtain ⟨T, hT, hiT⟩ := hK.support i hi
    have hsub : ({a,b} : Finset (Fin n)) ⊆ T.filter (fun j => c j = c a) := by
      simp [Finset.insert_subset_iff, (hsp.2 T hT).1, (hsp.2 T hT).2, hcab]
    have he : ({a,b} : Finset (Fin n)) = T.filter (fun j => c j = c a) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc.filter_card hK (c a) hT, Finset.card_pair hsp.1])
    rw [he]
    simp [hiT]
  obtain ⟨T, hT⟩ := hK.nonempty
  have hf : HullFaceIn X S {a,b} := (stackFaces_stacking_pairs X (by omega) hgp hs a b).mpr
    ⟨T, hT, hsp.2 T hT⟩
  obtain ⟨_, g, hgz, hpos⟩ := hf
  obtain ⟨r, hr⟩ := stackFaces_perturb X g (AffineMap.const ℝ _ (-1)) hpos
  let f := AffineMap.const ℝ (Fin 3 → ℝ) 1 - r • g
  have hfp (i : Fin n) (hi : i ∈ S) (he : c i = c a) : 0 < f (X i) := by
    change 0 < 1 - r * g (X i)
    rw [hgz i ((hclass i hi).mp he)]
    norm_num
  have hfn (i : Fin n) (hi : i ∈ S) (he : c i ≠ c a) : f (X i) < 0 := by
    have hh := hr i hi (fun hm => he ((hclass i hi).mpr hm))
    change 0 < -1 + r * g (X i) at hh
    change 1 - r * g (X i) < 0
    linarith
  cases hca : c a
  · refine ⟨-f, ?_⟩
    intro i hi
    constructor
    · intro hh
      change 0 < -f (X i)
      exact neg_pos.mpr (hfn i hi (by simp [hh, hca]))
    · intro hh
      change -f (X i) < 0
      exact neg_neg_of_pos (hfp i hi (hh.trans hca.symm))
  · refine ⟨f, ?_⟩
    intro i hi
    exact ⟨fun hh => hfp i hi (hh.trans hca.symm), fun hh => hfn i hi (by simp [hh, hca])⟩

end Laminar
