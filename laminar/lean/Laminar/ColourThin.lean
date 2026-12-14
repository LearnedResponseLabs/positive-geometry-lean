/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourBasic

noncomputable section
namespace Laminar
variable {n : ℕ}

lemma TetStack.degree_le_two {S : Finset (Fin n)} {K : Finset (Finset (Fin n))} (h : TetStack S K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) : ∀ T ∈ K, tileDegree K T ≤ 2 := by
  classical
  obtain ⟨c, hc, ht⟩ := hthin
  intro T hT
  obtain ⟨a, b, hab, hA⟩ := Finset.card_eq_two.mp (hc.filter_card h true hT)
  obtain ⟨d, e, hde, hB⟩ := Finset.card_eq_two.mp (hc.filter_card h false hT)
  have ha : a ∈ T ∧ c a = true := Finset.mem_filter.mp (hA.symm ▸ (by simp : a ∈ ({a,b} : Finset (Fin n))))
  have hb : b ∈ T ∧ c b = true := Finset.mem_filter.mp (hA.symm ▸ (by simp : b ∈ ({a,b} : Finset (Fin n))))
  have hd : d ∈ T ∧ c d = false := Finset.mem_filter.mp (hB.symm ▸ (by simp : d ∈ ({d,e} : Finset (Fin n))))
  have he : e ∈ T ∧ c e = false := Finset.mem_filter.mp (hB.symm ▸ (by simp : e ∈ ({d,e} : Finset (Fin n))))
  let A := K.filter fun U => a ∈ U ∧ b ∈ U
  let B := K.filter fun U => d ∈ U ∧ e ∈ U
  have hTA : T ∈ A := Finset.mem_filter.mpr ⟨hT, ha.1, hb.1⟩
  have hTB : T ∈ B := Finset.mem_filter.mpr ⟨hT, hd.1, he.1⟩
  have hAc : A.card ≤ 2 := ht a b hab (ha.2.trans hb.2.symm)
  have hBc : B.card ≤ 2 := ht d e hde (hd.2.trans he.2.symm)
  have hcover : (K.filter fun U => U ≠ T ∧ (T ∩ U).card = 3) ⊆ A.erase T ∪ B.erase T := by
    intro U hU
    obtain ⟨hUK, hUT, hface⟩ := Finset.mem_filter.mp hU
    let E := T ∩ U
    have hEc : E.card = 3 := hface
    have hsum := Finset.card_filter_add_card_filter_not (s := E) (fun x => c x = true)
    simp only [Bool.not_eq_true] at hsum
    have hsub (col : Bool) : (E.filter fun x => c x = col) ⊆ T.filter fun x => c x = col := by
      exact Finset.filter_subset_filter _ Finset.inter_subset_left
    have hle (col : Bool) : (E.filter fun x => c x = col).card ≤ 2 := by
      simpa [hc.filter_card h col hT] using Finset.card_le_card (hsub col)
    have htwo : (E.filter fun x => c x = true).card = 2 ∨
        (E.filter fun x => c x = false).card = 2 := by
      have := hle true; have := hle false; omega
    rcases htwo with htwo | htwo
    · have hEq := Finset.eq_of_subset_of_card_le (hsub true) (by rw [hc.filter_card h true hT, htwo])
      have hpair : ({a,b} : Finset (Fin n)) ⊆ U := by
        rw [← hA, ← hEq]
        exact (Finset.filter_subset _ _).trans Finset.inter_subset_right
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hUT,
        Finset.mem_filter.mpr ⟨hUK, hpair (by simp), hpair (by simp)⟩⟩)
    · have hEq := Finset.eq_of_subset_of_card_le (hsub false) (by rw [hc.filter_card h false hT, htwo])
      have hpair : ({d,e} : Finset (Fin n)) ⊆ U := by
        rw [← hB, ← hEq]
        exact (Finset.filter_subset _ _).trans Finset.inter_subset_right
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hUT,
        Finset.mem_filter.mpr ⟨hUK, hpair (by simp), hpair (by simp)⟩⟩)
  have hbound := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hTA, Finset.card_erase_of_mem hTB] at hbound
  unfold tileDegree
  omega

theorem thin_dual_path {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K)
    (hthin : ∃ c, Balanced K c ∧ Thin K c) : ∀ T ∈ K, tileDegree K T ≤ 2 := by
  exact h.degree_le_two hthin

end Laminar
