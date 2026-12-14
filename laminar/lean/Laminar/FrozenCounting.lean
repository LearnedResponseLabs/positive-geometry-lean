/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenLocal
noncomputable section
namespace Laminar
variable {n k : ℕ}

lemma frozen_pair_subsets {T : Finset (Fin n)} {inh : Finset (Finset (Fin n))}
    (hk : 1 ≤ k) (hT : T.card = k + 1) (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k)
    (U : Finset (Fin n)) :
    (∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ U = (T.erase x).erase y ∧ ∀ F ∈ inh, x ∉ F ∨ y ∉ F) ↔
      U ∈ (T \ frozenOmissions T inh).powersetCard (k - 1) := by
  classical
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl, hav⟩
    constructor
    · intro a ha
      obtain ⟨hay, hax, haT⟩ := by simpa only [Finset.mem_erase] using ha
      refine Finset.mem_sdiff.mpr ⟨haT, ?_⟩
      intro haQ
      have hF := (Finset.mem_filter.mp haQ).2
      rcases hav (T.erase a) hF with h | h
      · exact h (Finset.mem_erase.mpr ⟨hax.symm, hx⟩)
      · exact h (Finset.mem_erase.mpr ⟨hay.symm, hy⟩)
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx, hT]
      omega
  · rintro ⟨hU, hUc⟩
    have hUT : U ⊆ T := hU.trans Finset.sdiff_subset
    have hc : (T \ U).card = 2 := by
      rw [Finset.card_sdiff_of_subset hUT, hT, hUc]
      omega
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ T \ U := by rw [he]; simp
    have hy : y ∈ T \ U := by rw [he]; simp
    refine ⟨x, (Finset.mem_sdiff.mp hx).1, y, (Finset.mem_sdiff.mp hy).1, hxy, ?_, ?_⟩
    · ext a
      have ha : a ∈ T ∧ a ∉ U ↔ a = x ∨ a = y := by
        simpa only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using
          (show a ∈ T \ U ↔ a ∈ ({x, y} : Finset (Fin n)) from he ▸ Iff.rfl)
      simp only [Finset.mem_erase]
      have hsub := @hUT a
      tauto
    · intro F hF
      have hF' : F ∈ (frozenOmissions T inh).image T.erase := by rw [frozen_omissions_image hT hinh]; exact hF
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hF'
      have haT := (Finset.mem_filter.mp ha).1
      have haU : a ∉ U := fun h => (Finset.mem_sdiff.mp (hU h)).2 ha
      have haXY : a = x ∨ a = y := by
        have : a ∈ T \ U := Finset.mem_sdiff.mpr ⟨haT, haU⟩
        simpa [he] using this
      rcases haXY with rfl | rfl <;> simp

theorem simplex_point_admissible_card (X : Config n k) (hk : 1 ≤ k) (hgp : GeneralPosition X)
    {T : Finset (Fin n)} {p : Fin n} {inh : Finset (Finset (Fin n))} (hT : T.card = k + 1)
    (hp : X p ∈ interior (convexHull ℝ (X '' (T : Set (Fin n)))))
    (hinh : ∀ F ∈ inh, F ⊆ T ∧ F.card = k) :
    {τ : Finset (Fin n) | AdmissibleSplit X (insert p T) inh τ}.ncard = (k + 1 - inh.card).choose (k - 1) := by
  classical
  let R := T \ frozenOmissions T inh
  have hpT := frozen_interior_not_mem X hk hgp hT hp
  have hset : {τ : Finset (Fin n) | AdmissibleSplit X (insert p T) inh τ} =
      ↑((R.powersetCard (k - 1)).image (insert p)) := by
    ext τ
    rw [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image,
      simplex_point_admissible_iff X hk hgp hT hp hinh τ]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl, hav⟩
      exact ⟨(T.erase x).erase y,
        (frozen_pair_subsets hk hT hinh _).mp ⟨x, hx, y, hy, hxy, rfl, hav⟩, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨x, hx, y, hy, hxy, rfl, hav⟩ := (frozen_pair_subsets hk hT hinh U).mpr hU
      exact ⟨x, hx, y, hy, hxy, rfl, hav⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_iff.mpr ?_, Finset.card_powersetCard]
  · have hR : R.card = k + 1 - inh.card := by
      rw [Finset.card_sdiff_of_subset (show frozenOmissions T inh ⊆ T from Finset.filter_subset _ _),
        hT, frozen_omissions_card hT hinh]
    rw [hR]
  · intro U hU W hW he
    have hpU : p ∉ U := fun h => hpT (Finset.sdiff_subset ((Finset.mem_powersetCard.mp hU).1 h))
    have hpW : p ∉ W := fun h => hpT (Finset.sdiff_subset ((Finset.mem_powersetCard.mp hW).1 h))
    have hh := congrArg (fun S : Finset (Fin n) => S.erase p) he
    simpa [hpU, hpW] using hh

end Laminar
