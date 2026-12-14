/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesBeyond

noncomputable section
namespace Laminar
variable {n k : ℕ}
set_option maxHeartbeats 1000000

theorem stacking_facets (X : Config n k) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) (F : Finset (Fin n)) :
    SupportingIn X S F ↔ F.card = k ∧ ∃! s, s ∈ K ∧ F ⊆ s := by
  classical
  induction h generalizing F with
  | @simplex S hc =>
    constructor
    · intro hF
      exact ⟨hF.2.1, S, ⟨Finset.mem_singleton_self _, hF.1⟩,
        fun s hs => Finset.mem_singleton.mp hs.1⟩
    · rintro ⟨hFc, s, ⟨hs, hFs⟩, _⟩
      have he := Finset.mem_singleton.mp hs
      subst s
      exact (hullFace_supporting X hFc).mp (hullFace_small X hgp hc.le hFs)
  | @stack S A K p h hp hb ih =>
    have hno : ∀ s ∈ K, p ∉ s := fun s hs hm => hp (stacking_tile_subset X h s hs hm)
    have hpA : p ∉ A := fun hm => hp (hb.1.1 hm)
    have hnew : insert p A ∉ K := fun hm => hno _ hm (Finset.mem_insert_self _ _)
    have subeq : ∀ H : Finset (Fin n), H.card = k → p ∉ H → H ⊆ insert p A → H = A := by
      intro H hHc hpH hHA
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        exact (Finset.mem_insert.mp (hHA ha)).resolve_left (fun he => hpH (he ▸ ha))
      · rw [hb.1.2.1, hHc]
    rw [stackFaces_supporting_insert X hgp (stacking_card_lower X h) hp hb]
    constructor
    · rintro (⟨hpF, hF, hFA⟩ | ⟨hpF, hFT, hFc⟩)
      · obtain ⟨hFc, s, hs, hu⟩ := (ih F).mp hF
        refine ⟨hFc, s, ⟨Finset.mem_insert_of_mem hs.1, hs.2⟩, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht.1 with rfl | htK
        · exact False.elim (hFA (subeq F hFc hpF ht.2))
        · exact hu t ⟨htK, ht.2⟩
      · refine ⟨hFc, insert p A, ⟨Finset.mem_insert_self _ _, hFT⟩, ?_⟩
        intro s hs
        exact (Finset.mem_insert.mp hs.1).resolve_right (fun hsK => hno s hsK (hs.2 hpF))
    · rintro ⟨hFc, s, hs, hu⟩
      by_cases hpF : p ∈ F
      · right
        have he : s = insert p A := (Finset.mem_insert.mp hs.1).resolve_right
          (fun hsK => hno s hsK (hs.2 hpF))
        exact ⟨hpF, he ▸ hs.2, hFc⟩
      · left
        have hFA : F ≠ A := by
          intro he
          obtain ⟨_, t, ht, _⟩ := (ih A).mp hb.1
          have ht' : t = s := hu t ⟨Finset.mem_insert_of_mem ht.1, he.symm ▸ ht.2⟩
          have hnew' : insert p A = s := hu (insert p A)
            ⟨Finset.mem_insert_self _ _, he.symm ▸ Finset.subset_insert _ _⟩
          exact hno t ht.1 ((ht'.trans hnew'.symm).symm ▸ Finset.mem_insert_self _ _)
        have hsK : s ∈ K := (Finset.mem_insert.mp hs.1).resolve_left
          (fun he => hFA (subeq F hFc hpF (he ▸ hs.2)))
        refine ⟨hpF, (ih F).mpr ⟨hFc, s, ⟨hsK, hs.2⟩, ?_⟩, hFA⟩
        intro t ht
        exact hu t ⟨Finset.mem_insert_of_mem ht.1, ht.2⟩

end Laminar
