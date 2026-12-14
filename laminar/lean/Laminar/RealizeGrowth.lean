/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeBasic

noncomputable section
open Classical
namespace Laminar
variable {n : ℕ}

/-- A sequence of abstract stacking steps with a specified starting fill. -/
inductive RealizeGrowth : Finset (Fin n) → Finset (Finset (Fin n)) →
    Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | refl (S K) : RealizeGrowth S K S K
  | stack {A S F : Finset (Fin n)} {B K : Finset (Finset (Fin n))} {p : Fin n} :
      RealizeGrowth A B S K → p ∉ S → F.card = 3 → (∃! T, T ∈ K ∧ F ⊆ T) →
        RealizeGrowth A B (insert p S) (insert (insert p F) K)

lemma RealizeGrowth.tetStack {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (h : TetStack A B) : TetStack S K := by
  induction g with
  | refl => exact h
  | stack _ hp hF hu ih => exact TetStack.stack (ih h) hp hF hu

lemma RealizeGrowth.labels {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) : A ⊆ S := by
  induction g with
  | refl => rfl
  | stack _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

lemma RealizeGrowth.tiles {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) : B ⊆ K := by
  induction g with
  | refl => rfl
  | stack _ _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

lemma RealizeGrowth.trans {A S V : Finset (Fin n)} {B K L : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (g' : RealizeGrowth S K V L) : RealizeGrowth A B V L := by
  induction g' with
  | refl => exact g
  | stack _ hp hF hu ih => exact RealizeGrowth.stack (ih g) hp hF hu

/-- A cap on a facet still exposed at the end can be moved to the beginning. -/
lemma RealizeGrowth.cap_early {A S F : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (hA : TetStack A B) {p : Fin n} (hp : p ∉ S)
    (hF : F.card = 3) (hroot : ∃ U ∈ B, F ⊆ U) (hu : ∃! T, T ∈ K ∧ F ⊆ T) :
    RealizeGrowth (insert p A) (insert (insert p F) B) (insert p S) (insert (insert p F) K) := by
  induction g with
  | refl => exact RealizeGrowth.refl _ _
  | @stack S G B K q g hq hG hGuniq ih =>
    have hpS : p ∉ S := fun hm => hp (Finset.mem_insert_of_mem hm)
    have hpq : p ≠ q := fun he => hp (he ▸ Finset.mem_insert_self _ _)
    have hS := g.tetStack hA
    obtain ⟨U, hUB, hFU⟩ := hroot
    have hUK : U ∈ K := g.tiles hUB
    have hprev : ∃! T, T ∈ K ∧ F ⊆ T := by
      refine ⟨U, ⟨hUK, hFU⟩, ?_⟩
      intro V hV
      exact hu.unique ⟨Finset.mem_insert_of_mem hV.1, hV.2⟩ ⟨Finset.mem_insert_of_mem hUK, hFU⟩
    have hGF : G ≠ F := by
      intro he
      have heq : insert q G = U := hu.unique
        ⟨Finset.mem_insert_self _ _, by rw [← he]; exact Finset.subset_insert _ _⟩
        ⟨Finset.mem_insert_of_mem hUK, hFU⟩
      exact hq (hS.tile_subset U hUK (heq ▸ Finset.mem_insert_self _ _))
    have hGnot : ¬ G ⊆ insert p F := by
      intro hsub
      obtain ⟨V, ⟨hVK, hGV⟩, _⟩ := hGuniq
      have hpG : p ∉ G := fun hm => hpS (hS.tile_subset V hVK (hGV hm))
      apply hGF
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact (Finset.mem_insert.mp (hsub hi)).resolve_left (fun he => hpG (he ▸ hi))
      · omega
    have hnewuniq : ∃! T, T ∈ insert (insert p F) K ∧ G ⊆ T := by
      obtain ⟨V, hV, huniq⟩ := hGuniq
      refine ⟨V, ⟨Finset.mem_insert_of_mem hV.1, hV.2⟩, ?_⟩
      intro W hW
      rcases Finset.mem_insert.mp hW.1 with he | hW'
      · exact (hGnot (he ▸ hW.2)).elim
      · exact huniq W ⟨hW', hW.2⟩
    have hh := RealizeGrowth.stack (ih hA hpS ⟨U, hUB, hFU⟩ hprev)
      (show q ∉ insert p S by simpa [Ne.symm hpq] using hq) hG hnewuniq
    simpa only [Finset.insert_comm] using hh

/-- Any chosen tile can be the first tile of an abstract stacking. -/
lemma realize_growth_root {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) {T : Finset (Fin n)} (hT : T ∈ K) : RealizeGrowth T {T} S K := by
  induction h generalizing T with
  | tile hc =>
    have he := Finset.mem_singleton.mp hT
    subst T
    exact RealizeGrowth.refl _ _
  | @stack S F K p h hp hF hu ih =>
    rcases Finset.mem_insert.mp hT with he | hT
    · subst T
      obtain ⟨U, ⟨hUK, hFU⟩, huniq⟩ := hu
      have hU := h.tile_card U hUK
      have hpU : p ∉ U := fun hm => hp (h.tile_subset U hUK hm)
      have hpF : p ∉ F := fun hm => hpU (hFU hm)
      have hex : ∃ d ∈ U, d ∉ F := by
        by_contra! hh
        have hle := Finset.card_le_card hh
        omega
      obtain ⟨d, hdU, hdF⟩ := hex
      have hUd : insert d F = U := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hdU, hFU⟩) (by simp [Finset.card_insert_of_notMem hdF, hU, hF])
      have hdp : d ≠ p := fun he => hpU (he ▸ hdU)
      have hdnew : d ∉ insert p F := by simp [hdp, hdF]
      have hbase : ∃! V, V ∈ ({insert p F} : Finset (Finset (Fin n))) ∧ F ⊆ V := by
        refine ⟨insert p F, ⟨by simp, Finset.subset_insert _ _⟩, ?_⟩
        intro V hV; exact Finset.mem_singleton.mp hV.1
      have gbase := RealizeGrowth.stack (RealizeGrowth.refl (insert p F) {insert p F}) hdnew hF hbase
      have gbase' : RealizeGrowth (insert p F) {insert p F} (insert p U) (insert (insert p F) {U}) := by
        simpa only [Finset.insert_comm, hUd, Finset.pair_comm] using gbase
      have gold := ih hUK
      have gcap := gold.cap_early (TetStack.tile hU) hp hF
        ⟨U, Finset.mem_singleton_self _, hFU⟩ ⟨U, ⟨hUK, hFU⟩, huniq⟩
      exact gbase'.trans gcap
    · exact RealizeGrowth.stack (ih hT) hp hF hu

/-- Cut a growth sequence at any prescribed intermediate number of labels. -/
lemma RealizeGrowth.cut {A S : Finset (Fin n)} {B K : Finset (Finset (Fin n))}
    (g : RealizeGrowth A B S K) (m : ℕ) (ha : A.card ≤ m) (hs : m ≤ S.card) :
    ∃ C D, RealizeGrowth A B C D ∧ RealizeGrowth C D S K ∧ C.card = m := by
  induction g with
  | refl => exact ⟨_, _, RealizeGrowth.refl _ _, RealizeGrowth.refl _ _, by omega⟩
  | @stack S F B K p g hp hF hu ih =>
    by_cases hm : m ≤ S.card
    · obtain ⟨C, D, g₁, g₂, hc⟩ := ih hm
      exact ⟨C, D, g₁, RealizeGrowth.stack g₂ hp hF hu, hc⟩
    · refine ⟨insert p S, insert (insert p F) K, RealizeGrowth.stack g hp hF hu,
        RealizeGrowth.refl _ _, ?_⟩
      rw [Finset.card_insert_of_notMem hp] at hs ⊢
      omega

end Laminar
