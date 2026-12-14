/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! # Laminar, layer 6 (batch 4): the crossings of finitely many affine functions

An intersection of finitely many open intervals of `(0, 1)`, each cut out by an affine function `(1 - t) α + t β` with
`α, β` nonzero, is nonempty iff no function is negative at both ends and every crossing of an increasing function
comes before every crossing of a decreasing one. -/

noncomputable section

namespace Laminar

lemma crossing_lemma {ι : Type*} (S : Finset ι) (α β : ι → ℝ) (hα : ∀ i ∈ S, α i ≠ 0) (hβ : ∀ i ∈ S, β i ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i ∈ S, 0 < (1 - t) * α i + t * β i) ↔
      (∀ i ∈ S, 0 < α i ∨ 0 < β i) ∧
        ∀ i ∈ S, ∀ i' ∈ S, α i < 0 → β i' < 0 → α i / (α i - β i) < α i' / (α i' - β i') := by
  classical
  constructor
  · rintro ⟨t, ht0, ht1, hφ⟩
    have h1 : ∀ i ∈ S, 0 < α i ∨ 0 < β i := by
      intro i hi
      by_contra hcon
      push_neg at hcon
      have h := hφ i hi
      have a := lt_of_le_of_ne hcon.1 (hα i hi)
      have b := lt_of_le_of_ne hcon.2 (hβ i hi)
      nlinarith
    refine ⟨h1, fun i hi i' hi' hαi hβi' => ?_⟩
    have hβi : 0 < β i := (h1 i hi).resolve_left (not_lt.mpr hαi.le)
    have hαi' : 0 < α i' := (h1 i' hi').resolve_right (not_lt.mpr hβi'.le)
    have e1 : α i / (α i - β i) < t := by
      rw [div_lt_iff_of_neg (by linarith)]; nlinarith [hφ i hi]
    have e2 : t < α i' / (α i' - β i') := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith [hφ i' hi']
    linarith
  · rintro ⟨h1, h2⟩
    set Lo : Finset ℝ := insert 0 ((S.filter fun i => α i < 0).image fun i => α i / (α i - β i)) with hLo
    set Hi : Finset ℝ := insert 1 ((S.filter fun i => β i < 0).image fun i => α i / (α i - β i)) with hHi
    have hLne : Lo.Nonempty := ⟨0, by simp [hLo]⟩
    have hHne : Hi.Nonempty := ⟨1, by simp [hHi]⟩
    have hpair : ∀ a ∈ Lo, ∀ b ∈ Hi, a < b := by
      intro a ha b hb
      rw [hLo, Finset.mem_insert] at ha
      rw [hHi, Finset.mem_insert] at hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · norm_num
        · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hb
          rw [Finset.mem_filter] at hi'
          have hαi' : 0 < α i' := (h1 i' hi'.1).resolve_right (not_lt.mpr hi'.2.le)
          exact div_pos hαi' (by linarith [hi'.2])
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        rw [Finset.mem_filter] at hi
        have hβi : 0 < β i := (h1 i hi.1).resolve_left (not_lt.mpr hi.2.le)
        rcases hb with rfl | hb
        · rw [div_lt_one_of_neg (by linarith [hi.2])]; linarith
        · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hb
          rw [Finset.mem_filter] at hi'
          exact h2 i hi.1 i' hi'.1 hi.2 hi'.2
    have hlh : Lo.max' hLne < Hi.min' hHne := hpair _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)
    have hlo0 : 0 ≤ Lo.max' hLne := Finset.le_max' _ 0 (by simp [hLo])
    have hhi1 : Hi.min' hHne ≤ 1 := Finset.min'_le _ 1 (by simp [hHi])
    refine ⟨(Lo.max' hLne + Hi.min' hHne) / 2, by linarith, by linarith, ?_⟩
    intro i hi
    have ht0 : 0 < (Lo.max' hLne + Hi.min' hHne) / 2 := by linarith
    have ht1 : (Lo.max' hLne + Hi.min' hHne) / 2 < 1 := by linarith
    rcases lt_or_gt_of_ne (hα i hi) with hαi | hαi <;> rcases lt_or_gt_of_ne (hβ i hi) with hβi | hβi
    · exfalso
      rcases h1 i hi with h | h <;> linarith
    · -- third kind: the function is increasing
      have hmem : α i / (α i - β i) ∈ Lo := by
        rw [hLo]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hαi⟩, rfl⟩)
      have hle : α i / (α i - β i) ≤ Lo.max' hLne := Finset.le_max' Lo _ hmem
      have : α i / (α i - β i) < (Lo.max' hLne + Hi.min' hHne) / 2 := by linarith
      rw [div_lt_iff_of_neg (by linarith)] at this
      nlinarith
    · -- second kind: the function is decreasing
      have hmem : α i / (α i - β i) ∈ Hi := by
        rw [hHi]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hβi⟩, rfl⟩)
      have hle : Hi.min' hHne ≤ α i / (α i - β i) := Finset.min'_le Hi _ hmem
      have : (Lo.max' hLne + Hi.min' hHne) / 2 < α i / (α i - β i) := by linarith
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith
    · nlinarith

end Laminar
