-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.Comparison
import LuceCycles.Tier1.CycleFacts

open Equiv Equiv.Perm

namespace LuceCycles.Tier3

def colourLabel (n : ℕ) (v : Coloured (n / 2)) : Fin n :=
  auxiliaryLabels n (.inl v)

def middleLabel (n : ℕ) (v : Fin (n % 2)) : Fin n :=
  auxiliaryLabels n (.inr v)

theorem colourLabel_injective (n : ℕ) : Function.Injective (colourLabel n) :=
  (auxiliaryLabels n).injective.comp Sum.inl_injective

@[simp] theorem index_colourLabel_left (n : ℕ) (i : Fin (n / 2)) :
    index (colourLabel n (.inl i)) = index i := rfl

@[simp] theorem index_colourLabel_right (n : ℕ) (i : Fin (n / 2)) :
    index (colourLabel n (.inr i)) = n - i.val := by
  simp [colourLabel, auxiliaryLabels, Equiv.sumCongr, Equiv.sumComm, Sum.swap, index, Fin.val_rev]
  have hi := i.isLt
  omega

@[simp] theorem index_middleLabel (n : ℕ) (i : Fin (n % 2)) :
    index (middleLabel n i) = n / 2 + 1 := by
  change n / 2 + i.val + 1 = n / 2 + 1
  have hi := i.isLt
  omega

theorem colourLabel_mem_band {n M : ℕ} (v : Coloured (n / 2)) :
    colourLabel n v ∈ comparisonBand n M ↔ n / 2 - M < index (layer v) := by
  cases v with
  | inl i =>
    simp only [comparisonBand, Set.mem_setOf_eq, index_colourLabel_left]
    change (n / 2 - M < index i ∧ index i ≤ n - n / 2 + M) ↔ n / 2 - M < index i
    have hi := i.isLt
    unfold index
    omega
  | inr i =>
    simp only [comparisonBand, Set.mem_setOf_eq, index_colourLabel_right]
    change (n / 2 - M < n - i.val ∧ n - i.val ≤ n - n / 2 + M) ↔ n / 2 - M < index i
    have hi := i.isLt
    unfold index
    omega

theorem middleLabel_mem_band {n M : ℕ} (i : Fin (n % 2)) :
    middleLabel n i ∈ comparisonBand n M := by
  simp only [comparisonBand, Set.mem_setOf_eq, index_middleLabel]
  have hi := i.isLt
  omega

theorem band_card_le (n M : ℕ) : (comparisonBand n M).ncard ≤ 2 * M + 1 := by
  classical
  let S := comparisonBand n M
  have hindex (i : S) :
      index i.val - (n / 2 - M + 1) < 2 * M + 1 := by
    have hi := i.property
    change n / 2 - M < index i.val ∧ index i.val ≤ n - n / 2 + M at hi
    omega
  let f (i : S) : Fin (2 * M + 1) := ⟨index i.val - (n / 2 - M + 1), hindex i⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    have he := congrArg (fun k : Fin (2 * M + 1) => k.val) h
    have hi := i.property
    have hj := j.property
    change n / 2 - M < index i.val ∧ _ at hi
    change n / 2 - M < index j.val ∧ _ at hj
    dsimp [f, index] at he hi hj
    omega
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective f hinj

theorem colourLabel_semiconj {n : ℕ} (U V : Perm (Fin (n / 2))) :
    Function.Semiconj (colourLabel n) (twoColour U V) (auxiliaryPermutation U V) := by
  intro v
  simp [colourLabel, auxiliaryPermutation]

@[simp] theorem auxiliary_fixes_middle {n : ℕ} (U V : Perm (Fin (n / 2)))
    (v : Fin (n % 2)) : auxiliaryPermutation U V (middleLabel n v) = middleLabel n v := by
  simp [middleLabel, auxiliaryPermutation]

private theorem semiconj_perm_pow {α β : Type*} {f : α → β} {π : Perm α} {σ : Perm β}
    (h : Function.Semiconj f π σ) (k : ℕ) (a : α) :
    f ((π ^ k) a) = (σ ^ k) (f a) := by
  simpa only [Equiv.Perm.coe_pow] using h.iterate_right k a

theorem sameCycle_colourLabel {n : ℕ} (U V : Perm (Fin (n / 2))) (v u : Coloured (n / 2)) :
    (auxiliaryPermutation U V).SameCycle (colourLabel n v) (colourLabel n u) ↔
      (twoColour U V).SameCycle v u := by
  have h (k : ℕ) := semiconj_perm_pow (colourLabel_semiconj U V) k v
  constructor
  · intro hu
    obtain ⟨k, hk⟩ := hu.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact colourLabel_injective n ((h k).trans hk)⟩
  · intro hu
    obtain ⟨k, hk⟩ := hu.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← h k, hk]⟩

theorem auxCycle_colourLabel {n : ℕ} (U V : Perm (Fin (n / 2))) (v : Coloured (n / 2)) :
    markedCycle (auxiliaryPermutation U V) (colourLabel n v) =
      (markedCycle (twoColour U V) v).map ⟨colourLabel n, colourLabel_injective n⟩ := by
  ext j
  simp only [markedCycle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hj
    obtain ⟨k, rfl⟩ := hj.exists_nat_pow_eq
    exact ⟨(twoColour U V ^ k) v, ⟨(k : ℤ), by rw [zpow_natCast]⟩,
      semiconj_perm_pow (colourLabel_semiconj U V) k v⟩
  · rintro ⟨u, hu, rfl⟩
    exact (sameCycle_colourLabel U V v u).2 hu

theorem auxLength_colourLabel {n : ℕ} (U V : Perm (Fin (n / 2))) (v : Coloured (n / 2)) :
    cycleLength (auxiliaryPermutation U V) (colourLabel n v) = cycleLength (twoColour U V) v := by
  simp [cycleLength, auxCycle_colourLabel]

theorem auxLength_middleLabel {n : ℕ} (U V : Perm (Fin (n / 2))) (v : Fin (n % 2)) :
    cycleLength (auxiliaryPermutation U V) (middleLabel n v) = 1 :=
  Tier1.cycleLength_of_fixed _ _ (notMem_support.mpr (auxiliary_fixes_middle U V v))

theorem colourLabel_mem_region {n M : ℕ} (U V : Perm (Fin (n / 2))) (v : Coloured (n / 2)) :
    colourLabel n v ∈ comparisonRegion (auxiliaryPermutation U V) M ↔
      ∃ u ∈ markedCycle (twoColour U V) v, n / 2 - M < index (layer u) := by
  constructor
  · rintro ⟨j, hj, hs⟩
    have hj' : j ∈ markedCycle (auxiliaryPermutation U V) (colourLabel n v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    rw [auxCycle_colourLabel] at hj'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hj'
    exact ⟨u, hu, (colourLabel_mem_band u).mp hj⟩
  · rintro ⟨u, hu, hb⟩
    exact ⟨colourLabel n u, (colourLabel_mem_band u).mpr hb,
      (sameCycle_colourLabel U V v u).mpr (Finset.mem_filter.mp hu).2⟩

end LuceCycles.Tier3
