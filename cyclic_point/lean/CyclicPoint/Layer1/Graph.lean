/- SPDX-License-Identifier: Apache-2.0
Exchange paths by decreasing the number of labels outside the destination. -/
import CyclicPoint.Layer1.Even
import Mathlib.Tactic.Tauto
noncomputable section
namespace CyclicPoint.Layer1
variable {n r : ℕ}
lemma exchangePath (I J : Bases n r) : Relation.ReflTransGen exchange I J := by
  suffices ∀ d (I J : Bases n r), (I.1 \ J.1).card = d →
      Relation.ReflTransGen exchange I J from this _ I J rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro I J hd
    by_cases hzero : d = 0
    · have hsub : I.1 ⊆ J.1 := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (hd.trans hzero))
      have heq : I = J := Subtype.ext
        (Finset.eq_of_subset_of_card_le hsub (by rw [I.2,J.2]))
      subst J
      exact Relation.ReflTransGen.refl
    · have hne : (I.1 \ J.1).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a,ha⟩ := hne
      obtain ⟨haI,haJ⟩ := Finset.mem_sdiff.mp ha
      have hcard : (J.1 \ I.1).card = d :=
        (Finset.card_sdiff_comm (J.2.trans I.2.symm)).trans hd
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (J.1 \ I.1).card by omega)
      obtain ⟨hbJ,hbI⟩ := Finset.mem_sdiff.mp hb
      have hab : a ≠ b := by intro h; subst b; exact hbI haI
      have hbnot : b ∉ I.1.erase a := fun hh => hbI (Finset.mem_of_mem_erase hh)
      let H : Bases n r := ⟨insert b (I.1.erase a), by
        rw [Finset.card_insert_of_notMem hbnot, Finset.card_erase_of_mem haI, I.2]
        have := Finset.card_pos.mpr (show I.1.Nonempty from ⟨a,haI⟩)
        have := I.2
        omega⟩
      have hedge : I.1 \ H.1 = {a} := by
        ext z
        simp only [H, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        by_cases hza : z = a
        · subst z; simp [haI, hab]
        · tauto
      have hdifference : H.1 \ J.1 = (I.1 \ J.1).erase a := by
        ext z
        simp only [H, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzb : z = b
        · subst z; simp [hbJ]
        · tauto
      have hlt : (H.1 \ J.1).card < d := by
        rw [hdifference, Finset.card_erase_of_mem ha, hd]
        omega
      exact (ih _ hlt H J rfl).head (by unfold exchange; rw [hedge]; simp)

theorem exchangeConnected (hr : 0 < r) (hrn : r < n) (I J : Bases n r) :
    Relation.ReflTransGen exchange I J := exchangePath I J
end CyclicPoint.Layer1
