/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskCombinatorics

noncomputable section
namespace Laminar
variable {n : ℕ}

/-- The tile graph on the fixed ambient vertex type; unused tiles are isolated. -/
def diskFullGraph (K : Finset (Finset (Fin n))) : SimpleGraph (Finset (Fin n)) :=
  SimpleGraph.fromRel fun A B => A ∈ K ∧ B ∈ K ∧ (A ∩ B).card = 3

lemma disk_full_adj {K : Finset (Finset (Fin n))} {A B : Finset (Fin n)} :
    (diskFullGraph K).Adj A B ↔ A ≠ B ∧ A ∈ K ∧ B ∈ K ∧ (A ∩ B).card = 3 := by
  simp only [diskFullGraph, SimpleGraph.fromRel_adj, Finset.inter_comm B A]
  tauto

lemma disk_tile_adj {K : Finset (Finset (Fin n))} {A B : K} :
    (tileGraph K).Adj A B ↔ A ≠ B ∧ (A.val ∩ B.val).card = 3 := by
  simp [tileGraph, SimpleGraph.fromRel_adj, Finset.inter_comm B.val A.val]

lemma disk_new_inter {S F U : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hFc : F.card = 3) (hUK : U ∈ K)
    (hFU : F ⊆ U) (hu : ∀ T, T ∈ K ∧ F ⊆ T → T = U)
    {T : Finset (Fin n)} (hT : T ∈ K) : (insert p F ∩ T).card = 3 ↔ T = U := by
  have hpT : p ∉ T := fun hm => hp (h.tile_subset T hT hm)
  have he : insert p F ∩ T = F ∩ T := by ext a; simp; aesop
  rw [he]
  constructor
  · intro hc
    have heq : F ∩ T = F := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact hu T ⟨hT, heq ▸ Finset.inter_subset_right⟩
  · rintro rfl
    rw [Finset.inter_eq_left.mpr hFU, hFc]

lemma disk_full_stack {S F U : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n}
    (h : TetStack S K) (hp : p ∉ S) (hFc : F.card = 3) (hUK : U ∈ K)
    (hFU : F ⊆ U) (hu : ∀ T, T ∈ K ∧ F ⊆ T → T = U) :
    diskFullGraph (insert (insert p F) K) = diskFullGraph K ⊔ SimpleGraph.edge (insert p F) U := by
  classical
  have hn : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
  have hne : insert p F ≠ U := fun he => hn (he ▸ hUK)
  ext A B
  simp only [SimpleGraph.sup_adj, disk_full_adj, SimpleGraph.edge_adj]
  by_cases ha : A = insert p F <;> by_cases hb : B = insert p F
  · subst A; subst B; simp
  · subst A
    by_cases hB : B ∈ K
    · rw [disk_new_inter h hp hFc hUK hFU hu hB]
      simp [hn, hB, hb, Ne.symm hb, hne]
    · have hBU : B ≠ U := fun he => hB (he ▸ hUK)
      simp [hn, hB, hb, hBU]
  · subst B
    by_cases hA : A ∈ K
    · rw [Finset.inter_comm A, disk_new_inter h hp hFc hUK hFU hu hA]
      simp [hn, hA, ha, hne]
    · have hAU : A ≠ U := fun he => hA (he ▸ hUK)
      simp [hn, hA, ha, hAU]
  · simp [ha, hb]

lemma TetStack.disk_full_acyclic {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : (diskFullGraph K).IsAcyclic := by
  induction h with
  | @tile T hc =>
    have he : diskFullGraph {T} = ⊥ := by
      ext A B
      simp only [disk_full_adj, SimpleGraph.bot_adj, Finset.mem_singleton]
      aesop
    rw [he]
    exact SimpleGraph.isAcyclic_bot
  | @stack S F K p h hp hFc hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, hu⟩ := hu
    rw [disk_full_stack h hp hFc hUK hFU hu]
    apply ih.sup_edge_of_not_reachable
    have hn : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
    rintro ⟨w⟩
    cases w with
    | nil => exact hn hUK
    | cons hadj w => exact hn (disk_full_adj.mp hadj).2.1

lemma TetStack.disk_connected {S : Finset (Fin n)} {K : Finset (Finset (Fin n))}
    (h : TetStack S K) : (tileGraph K).Connected := by
  classical
  induction h with
  | @tile T hc => exact SimpleGraph.Connected.of_subsingleton
  | @stack S F K p h hp hFc hu ih =>
    obtain ⟨U, ⟨hUK, hFU⟩, hu⟩ := hu
    let f : tileGraph K →g tileGraph (insert (insert p F) K) :=
      { toFun := fun A => ⟨A.val, Finset.mem_insert_of_mem A.property⟩
        map_rel' := by
          intro A B hab
          obtain ⟨hne, hc⟩ := disk_tile_adj.mp hab
          exact disk_tile_adj.mpr ⟨fun he => hne (Subtype.ext (Subtype.mk.inj he)), hc⟩ }
    let u : K := ⟨U, hUK⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨f u, ?_⟩
    intro A
    rcases Finset.mem_insert.mp A.property with he | ha
    · have hne : (f u).val ≠ A.val := by
        intro heq
        have hn : insert p F ∉ K := fun hm => hp (h.tile_subset _ hm (by simp))
        exact hn ((heq.trans he) ▸ hUK)
      apply SimpleGraph.Adj.reachable
      apply disk_tile_adj.mpr
      refine ⟨fun hh => hne (congrArg Subtype.val hh), ?_⟩
      change (U ∩ A.val).card = 3
      rw [he, Finset.inter_comm]
      exact (disk_new_inter h hp hFc hUK hFU hu hUK).mpr rfl
    · exact (ih u ⟨A.val, ha⟩).map f

theorem tileGraph_isTree {K : Finset (Finset (Fin n))} (h : TetStack Finset.univ K) : (tileGraph K).IsTree := by
  refine ⟨h.disk_connected, ?_⟩
  let f : tileGraph K →g diskFullGraph K :=
    { toFun := Subtype.val
      map_rel' := by
        intro A B hab
        obtain ⟨hne, hc⟩ := disk_tile_adj.mp hab
        exact disk_full_adj.mpr ⟨fun he => hne (Subtype.ext he), A.property, B.property, hc⟩ }
  exact h.disk_full_acyclic.comap f Subtype.val_injective

end Laminar
