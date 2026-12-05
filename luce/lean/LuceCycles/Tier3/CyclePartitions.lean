-- SPDX-License-Identifier: Apache-2.0
import Mathlib.GroupTheory.Perm.Centralizer

open Equiv Equiv.Perm
open scoped BigOperators

namespace LuceCycles.Tier3

private theorem card_cycleOn_univ (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card {π : Perm α // π.IsCycleOn Set.univ} = (Fintype.card α - 1).factorial := by
  classical
  by_cases hn : 2 ≤ Fintype.card α
  · letI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hiff (π : Perm α) : π.IsCycleOn Set.univ ↔ π.cycleType = {Fintype.card α} := by
      constructor
      · intro h
        have hm (x : α) : π x ≠ x := h.apply_ne Set.nontrivial_univ (Set.mem_univ x)
        obtain ⟨x⟩ := (inferInstance : Nonempty α)
        have hc : π.IsCycle := ⟨x, hm x, fun y _ => h.2 (Set.mem_univ x) (Set.mem_univ y)⟩
        have hs : π.support = Finset.univ := by ext y; simp [hm]
        rw [hc.cycleType, hs, Finset.card_univ]
      · intro h
        have hc : π.IsCycle := by
          apply card_cycleType_eq_one.mp
          rw [h]
          rfl
        have hs : π.support = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [← sum_cycleType, h, Multiset.sum_singleton]
        refine ⟨π.bijOn (by simp), fun x _ y _ => hc.sameCycle ?_ ?_⟩
        · exact mem_support.1 (hs ▸ Finset.mem_univ x)
        · exact mem_support.1 (hs ▸ Finset.mem_univ y)
    rw [Nat.card_congr (Equiv.subtypeEquivProp (funext fun π => propext (hiff π)))]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa using (card_of_cycleType_singleton (α := α) hn le_rfl)
  · letI : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    letI : Unique {π : Perm α // π.IsCycleOn Set.univ} :=
      ⟨⟨1, isCycleOn_of_subsingleton _ _⟩, fun π => Subtype.ext (Subsingleton.elim _ _)⟩
    have h : Fintype.card α - 1 = 0 := by omega
    simp [h, Nat.card_eq_fintype_card]

private abbrev Fiber {α β : Type*} (block : α → β) (b : β) := {x // block x = b}

private def joinBlocks {α β : Type*} (block : α → β) (f : ∀ b, Perm (Fiber block b)) : Perm α :=
  (Equiv.sigmaFiberEquiv block).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv block))

private theorem joinBlocks_mem {α β : Type*} (block : α → β) (f : ∀ b, Perm (Fiber block b))
    (x : α) : block (joinBlocks block f x) = block x :=
  (f (block x) ⟨x, rfl⟩).property

private theorem joinBlocks_restrict {α β : Type*} (block : α → β) (f : ∀ b, Perm (Fiber block b))
    (b : β) :
    (joinBlocks block f).subtypePerm
      (fun x => by rw [show block (joinBlocks block f x) = block x from joinBlocks_mem block f x]
                    : ∀ x, block (joinBlocks block f x) = b ↔ block x = b) = f b := by
  apply Equiv.ext
  rintro ⟨x, hx⟩
  subst b
  rfl

private theorem blocks_of_cycles {α β : Type*} {block : α → β} {π : Perm α}
    (h : ∀ x y, π.SameCycle x y ↔ block x = block y) (x : α) : block (π x) = block x :=
  ((h x (π x)).1 (sameCycle_apply_right.mpr (SameCycle.refl π x))).symm

private def cyclePartitionEquiv {α β : Type*} [Finite α] (block : α → β) :
    {π : Perm α // ∀ x y, π.SameCycle x y ↔ block x = block y} ≃
      (∀ b, {π : Perm (Fiber block b) // π.IsCycleOn Set.univ}) where
  toFun := fun ⟨π, hπ⟩ b =>
    let hr (x : α) : block (π x) = b ↔ block x = b := by rw [blocks_of_cycles hπ]
    ⟨π.subtypePerm hr, ⟨(π.subtypePerm hr).bijOn (by simp), fun x _ y _ =>
      ((hπ x y).2 (x.property.trans y.property.symm)).subtypePerm⟩⟩
  invFun := fun f =>
    let π := joinBlocks block fun b => (f b).val
    ⟨π, fun x y => by
      have h (z : α) : block (π z) = block z := joinBlocks_mem block _ z
      constructor
      · intro hs
        obtain ⟨t, rfl⟩ := hs.exists_nat_pow_eq
        clear hs
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ', mul_apply, h, ← ih]
      · intro hb
        let x' : Fiber block (block x) := ⟨x, rfl⟩
        let y' : Fiber block (block x) := ⟨y, hb.symm⟩
        have hs := (f (block x)).property.2 (Set.mem_univ x') (Set.mem_univ y')
        rw [← joinBlocks_restrict block (fun b => (f b).val) (block x)] at hs
        exact sameCycle_subtypePerm.mp hs⟩
  left_inv := by
    intro ⟨π, hπ⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv := by
    intro f
    funext b
    apply Subtype.ext
    exact joinBlocks_restrict block (fun b => (f b).val) b

theorem cycle_partition_card {r k : ℕ} (block : Fin r → Fin k) :
    {π : Perm (Fin r) | ∀ i j, π.SameCycle i j ↔ block i = block j}.ncard =
      ∏ b : Fin k, (Set.ncard {i | block i = b} - 1).factorial := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card {π : Perm (Fin r) // ∀ i j, π.SameCycle i j ↔ block i = block j} = _
  rw [Nat.card_congr (cyclePartitionEquiv block), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro b _
  rw [card_cycleOn_univ]
  congr 2
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl (Fiber block b))

end LuceCycles.Tier3
