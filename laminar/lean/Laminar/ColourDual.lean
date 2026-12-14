/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourIncidence

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.tile_inter_card_le {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {T U : Finset (Fin n)} (hT : T ∈ K) (hU : U ∈ K) (hne : T ≠ U) :
    (T ∩ U).card ≤ 3 := by
  classical
  have hTc := h.tile_card T hT
  have hUc := h.tile_card U hU
  have hle := Finset.card_le_card (Finset.inter_subset_left : T ∩ U ⊆ T)
  by_contra! hgt
  have heT : T ∩ U = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have heU : T ∩ U = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (heT.symm.trans heU)

lemma colour_stack_inter {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) {T : Finset (Fin n)} (hT : T ∈ K) :
    insert p F ∩ T = F ∩ T := by
  have hpT : p ∉ T := fun hm => hp (h.tile_subset T hT hm)
  ext a
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | ha, hT⟩
    · exact False.elim (hpT hT)
    · exact ⟨ha, hT⟩
  · rintro ⟨haF, haT⟩
    exact ⟨Or.inr haF, haT⟩

lemma colour_stack_neighbour_iff {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3)
    {U : Finset (Fin n)} (hU : U ∈ K) (hFU : F ⊆ U)
    (hu : ∀ T, T ∈ K ∧ F ⊆ T → T = U) {T : Finset (Fin n)} (hT : T ∈ K) :
    (insert p F ∩ T).card = 3 ↔ T = U := by
  rw [colour_stack_inter h hp hT]
  constructor
  · intro hc
    have he : F ∩ T = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hu T ⟨hT, he ▸ Finset.inter_subset_right⟩
  · rintro rfl
    rw [Finset.inter_eq_left.mpr hFU, hF]

lemma colour_stack_new_degree {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3) (hu : ∃! U, U ∈ K ∧ F ⊆ U) :
    tileDegree (insert (insert p F) K) (insert p F) = 1 := by
  classical
  obtain ⟨U, ⟨hU, hFU⟩, hu⟩ := hu
  have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
  have he : ((insert (insert p F) K).filter fun T => T ≠ insert p F ∧ (insert p F ∩ T).card = 3) = {U} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hT, hne, hc⟩
      · exact False.elim (hne rfl)
      · exact (colour_stack_neighbour_iff h hp hF hU hFU hu hT).mp hc
    · rintro rfl
      exact ⟨Or.inr hU, fun he => hnew (he ▸ hU),
        (colour_stack_neighbour_iff h hp hF hU hFU hu hU).mpr rfl⟩
  unfold tileDegree
  rw [he, Finset.card_singleton]

lemma colour_stack_old_degree {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hF : F.card = 3)
    {U : Finset (Fin n)} (hU : U ∈ K) (hFU : F ⊆ U)
    (hu : ∀ T, T ∈ K ∧ F ⊆ T → T = U) {T : Finset (Fin n)} (hT : T ∈ K) :
    tileDegree (insert (insert p F) K) T = tileDegree K T + if T = U then 1 else 0 := by
  classical
  have hnew : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
  have hnT : insert p F ≠ T := fun he => hnew (he.symm ▸ hT)
  have hc : ((T ∩ insert p F).card = 3) ↔ T = U := by
    rw [Finset.inter_comm]
    exact colour_stack_neighbour_iff h hp hF hU hFU hu hT
  unfold tileDegree
  rw [Finset.filter_insert]
  by_cases he : T = U
  · rw [if_pos ⟨hnT, hc.mpr he⟩, Finset.card_insert_of_notMem (by simp [hnew]), if_pos he]
  · rw [if_neg (fun hh => he (hc.mp hh.2)), if_neg he, Nat.add_zero]

end Laminar
