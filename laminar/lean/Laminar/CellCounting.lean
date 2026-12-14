/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellSides
noncomputable section
namespace Laminar
variable {k : ℕ}

lemma sides_disjoint (X : Config (k + 2) k) : Disjoint (posSide X) (negSide X) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hp hn
  have hp' : 0 < cellCircuit X i := (Finset.mem_filter.mp hp).2
  have hn' : cellCircuit X i < 0 := (Finset.mem_filter.mp hn).2
  linarith

lemma splitPairs_eq (X : Config (k + 2) k) (hgp : GeneralPosition X) :
    splitPairs X = sameSidePairs (posSide X) (negSide X) := by
  classical
  ext p
  simp only [splitPairs, Finset.mem_filter, sameSidePairs, Finset.mem_union]
  constructor
  · rintro ⟨_, i, j, hij, rfl, hs⟩
    rcases mul_pos_iff.mp ((splitPair_iff X hgp hij).mp hs) with h | h
    · left
      apply Finset.mem_powersetCard.mpr
      exact ⟨by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, posSide, h.1, h.2], Finset.card_pair hij⟩
    · right
      apply Finset.mem_powersetCard.mpr
      exact ⟨by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, negSide, h.1, h.2], Finset.card_pair hij⟩
  · rintro (hp | hp)
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
        i, j, hij, rfl, (splitPair_iff X hgp hij).mpr ?_⟩
      exact mul_pos (Finset.mem_filter.mp (hsub (by simp))).2
        (Finset.mem_filter.mp (hsub (by simp))).2
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
        i, j, hij, rfl, (splitPair_iff X hgp hij).mpr ?_⟩
      exact mul_pos_of_neg_of_neg (Finset.mem_filter.mp (hsub (by simp))).2
        (Finset.mem_filter.mp (hsub (by simp))).2

theorem splitPairs_card (X : Config (k + 2) k) (hgp : GeneralPosition X) :
    (splitPairs X).card = (posSide X).card.choose 2 + (negSide X).card.choose 2 := by
  rw [splitPairs_eq X hgp]
  exact circuit_pair_count _ _ (sides_disjoint X)

theorem side_admissible_iff {α : Type*} [DecidableEq α] (S A : Finset α) (hA : A ⊆ S) :
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ A ⊆ {i, j}) ↔ 2 ≤ S.card ∧ A.card ≤ 2 := by
  constructor
  · rintro ⟨i, hi, j, hj, hij, ha⟩
    have hp : ({i,j} : Finset α) ⊆ S := by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi,hj]
    have hs := Finset.card_le_card hp
    have ha' := Finset.card_le_card ha
    simpa [Finset.card_pair hij] using And.intro hs ha'
  · rintro ⟨hs, ha⟩
    obtain ⟨p, hap, hps, hp⟩ := Finset.exists_subsuperset_card_eq hA ha hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp
    exact ⟨i, hps (by simp), j, hps (by simp), hij, hap⟩
end Laminar
