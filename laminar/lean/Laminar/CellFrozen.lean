/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellAvoidance
import Laminar.CellCounting
noncomputable section
namespace Laminar
variable {k : ℕ}

lemma supporting_complement (X : Config (k+2) k) (hgp : GeneralPosition X)
    {Fs : Finset (Fin (k+2))} (hF : Supporting X Fs) :
    ∃ a ∈ posSide X, ∃ b ∈ negSide X, Finset.univ \ Fs = {a,b} := by
  classical
  have hc : (Finset.univ \ Fs).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hF.1]
    omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∉ Fs := by have : a ∈ Finset.univ \ Fs := he.symm ▸ (by simp); simpa using this
  have hb : b ∉ Fs := by have : b ∈ Finset.univ \ Fs := he.symm ▸ (by simp); simpa using this
  have hs := (supporting_iff X hgp hab).mp (hF.2 a b hab ha hb)
  rcases mul_neg_iff.mp hs with h | h
  · exact ⟨a, by simpa [posSide] using h.1, b, by simpa [negSide] using h.2, he⟩
  · exact ⟨b, by simpa [posSide] using h.2, a, by simpa [negSide] using h.1,
      he.trans (Finset.pair_comm _ _)⟩

lemma supporting_side_omission (X : Config (k+2) k) (hgp : GeneralPosition X)
    {Fs : Finset (Fin (k+2))} (hF : Supporting X Fs) :
    ((posSide X) \ Fs).card = 1 ∧ ((negSide X) \ Fs).card = 1 := by
  classical
  obtain ⟨a, ha, b, hb, he⟩ := supporting_complement X hgp hF
  have hm (m) : m ∉ Fs ↔ m = a ∨ m = b := by
    have := congrArg (fun s : Finset (Fin (k+2)) => m ∈ s) he
    simpa using this
  have hab : b ∉ posSide X := fun h => Finset.disjoint_left.mp (sides_disjoint X) h hb
  have hba : a ∉ negSide X := fun h => Finset.disjoint_left.mp (sides_disjoint X) ha h
  have hp : posSide X \ Fs = {a} := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_singleton, hm]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · rfl
      · exact (hab h).elim
    · rintro rfl
      exact ⟨ha, Or.inl rfl⟩
  have hn : negSide X \ Fs = {b} := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_singleton, hm]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · exact (hba h).elim
      · rfl
    · rintro rfl
      exact ⟨hb, Or.inr rfl⟩
  simp [hp, hn]

lemma omission_subset_pair_iff {α : Type*} [DecidableEq α] (S Fs : Finset α)
    (hcard : (S \ Fs).card = 1) {i j : α} (hi : i ∈ S) (hj : j ∈ S) :
    S \ Fs ⊆ {i,j} ↔ ¬ (i ∈ Fs ∧ j ∈ Fs) := by
  have hne : (S \ Fs).Nonempty := Finset.card_pos.mp (by omega)
  have huniq := Finset.card_le_one.mp (show (S \ Fs).card ≤ 1 by omega)
  constructor
  · intro h ⟨hiF, hjF⟩
    obtain ⟨a, ha⟩ := hne
    have := h ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact (Finset.mem_sdiff.mp ha).2 hiF
    · exact (Finset.mem_sdiff.mp ha).2 hjF
  · intro h a ha
    by_cases hiF : i ∈ Fs
    · have hjF : j ∉ Fs := fun hjF => h ⟨hiF, hjF⟩
      have he := huniq a ha j (Finset.mem_sdiff.mpr ⟨hj, hjF⟩)
      simp [he]
    · have he := huniq a ha i (Finset.mem_sdiff.mpr ⟨hi, hiF⟩)
      simp [he]

lemma touched_subset_pair_iff (S : Finset (Fin (k+2))) (inh : Finset (Finset (Fin (k+2))))
    (hone : ∀ Fs ∈ inh, (S \ Fs).card = 1) {i j : Fin (k+2)} (hi : i ∈ S) (hj : j ∈ S) :
    touched S inh ⊆ {i,j} ↔ ∀ Fs ∈ inh, ¬ (i ∈ Fs ∧ j ∈ Fs) := by
  classical
  constructor
  · intro ht Fs hFs
    apply (omission_subset_pair_iff S Fs (hone Fs hFs) hi hj).mp
    intro a ha
    exact ht (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, Fs, hFs, (Finset.mem_sdiff.mp ha).2⟩)
  · intro h a ha
    obtain ⟨haS, Fs, hFs, haF⟩ := Finset.mem_filter.mp ha
    exact (omission_subset_pair_iff S Fs (hone Fs hFs) hi hj).mpr (h Fs hFs)
      (Finset.mem_sdiff.mpr ⟨haS, haF⟩)

/-- This inherited export uses Supporting for every member of the inherited family. -/
theorem frozen_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) (inh : Finset (Finset (Fin (k + 2))))
    (hinh : ∀ Fs ∈ inh, Supporting X Fs) :
    Frozen X inh ↔
      ((posSide X).card ≤ 1 ∨ 3 ≤ (touched (posSide X) inh).card) ∧
        ((negSide X).card ≤ 1 ∨ 3 ≤ (touched (negSide X) inh).card) := by
  classical
  have hsides : ∀ S ∈ ({posSide X, negSide X} : Finset (Finset (Fin (k+2)))),
      ∀ Fs ∈ inh, (S \ Fs).card = 1 := by
    intro S hS Fs hFs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact (supporting_side_omission X hgp (hinh Fs hFs)).1
    · exact (supporting_side_omission X hgp (hinh Fs hFs)).2
  have hpair (i j : Fin (k+2)) (hij : i ≠ j) :
      SplitPair X hij ↔ (i ∈ posSide X ∧ j ∈ posSide X) ∨ (i ∈ negSide X ∧ j ∈ negSide X) := by
    rw [splitPair_iff X hgp hij, mul_pos_iff]
    simp [posSide, negSide]
  have hn : ¬ Frozen X inh ↔
      (2 ≤ (posSide X).card ∧ (touched (posSide X) inh).card ≤ 2) ∨
      (2 ≤ (negSide X).card ∧ (touched (negSide X) inh).card ≤ 2) := by
    have hc (S) := side_admissible_iff S (touched S inh) (Finset.filter_subset _ _)
    rw [← hc (posSide X), ← hc (negSide X)]
    simp only [Frozen, not_forall, not_exists, not_and, Classical.not_not]
    constructor
    · rintro ⟨i, j, hij, hs, hav⟩
      have hh : ∀ Fs ∈ inh, ¬ (i ∈ Fs ∧ j ∈ Fs) := fun Fs hFs =>
        (avoids_iff X hgp hij hs Fs (hinh Fs hFs)).mp (hav Fs hFs)
      rcases (hpair i j hij).mp hs with h | h
      · exact Or.inl ⟨i, h.1, j, h.2, hij,
          (touched_subset_pair_iff _ inh (hsides _ (by simp)) h.1 h.2).mpr hh⟩
      · exact Or.inr ⟨i, h.1, j, h.2, hij,
          (touched_subset_pair_iff _ inh (hsides _ (by simp)) h.1 h.2).mpr hh⟩
    · rintro (⟨i, hi, j, hj, hij, ht⟩ | ⟨i, hi, j, hj, hij, ht⟩)
      · have hs := (hpair i j hij).mpr (Or.inl ⟨hi,hj⟩)
        refine ⟨i,j,hij,hs,?_⟩
        intro Fs hFs
        exact (avoids_iff X hgp hij hs Fs (hinh Fs hFs)).mpr
          ((touched_subset_pair_iff _ inh (hsides _ (by simp)) hi hj).mp ht Fs hFs)
      · have hs := (hpair i j hij).mpr (Or.inr ⟨hi,hj⟩)
        refine ⟨i,j,hij,hs,?_⟩
        intro Fs hFs
        exact (avoids_iff X hgp hij hs Fs (hinh Fs hFs)).mpr
          ((touched_subset_pair_iff _ inh (hsides _ (by simp)) hi hj).mp ht Fs hFs)
  rw [← not_iff_not, hn]
  omega
end Laminar
