/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskBoundary
import Mathlib.GroupTheory.Perm.Cycle.Basic

noncomputable section
namespace Laminar
open Equiv Equiv.Perm

lemma disk_sameCycle_mono {α : Type*} [Fintype α] {f g : Perm α}
    (hs : ∀ x, g.SameCycle x (f x)) {x y : α} (h : f.SameCycle x y) : g.SameCycle x y := by
  classical
  obtain ⟨m, hlo, hhi, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq f h
  rw [← hm]
  clear h hm hlo hhi y
  induction m with
  | zero => exact .rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (hs _)

lemma disk_cycle_insert {α : Type*} [Fintype α] [DecidableEq α]
    {f : Perm α} {s : Set α} (hf : f.IsCycleOn s) {a x : α}
    (ha : a ∉ s) (hfa : f a = a) (hx : x ∈ s) :
    (Equiv.swap a (f x) * f).IsCycleOn (insert a s) := by
  let g := Equiv.swap a (f x) * f
  have hfx : f x ∈ s := hf.1.mapsTo hx
  have hax : a ≠ x := fun he => ha (he.symm ▸ hx)
  have hafx : a ≠ f x := fun he => ha (he.symm ▸ hfx)
  have hga : g a = f x := by simp [g, Equiv.Perm.mul_apply, hfa]
  have hgx : g x = a := by simp [g, Equiv.Perm.mul_apply]
  have hother {y : α} (hya : y ≠ a) (hyx : y ≠ x) : g y = f y := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      exact hya (f.injective (he.trans hfa.symm))
    · exact fun he => hyx (f.injective he)
  have hstep : ∀ y, g.SameCycle y (f y) := by
    intro y
    by_cases hyx : y = x
    · subst y
      refine ⟨2, ?_⟩
      change (g ^ (2 : ℕ)) x = f x
      rw [pow_two, Equiv.Perm.mul_apply, hgx, hga]
    by_cases hya : y = a
    · subst y; simpa only [hfa] using Equiv.Perm.SameCycle.refl g a
    · rw [← hother hya hyx]
      exact Equiv.Perm.SameCycle.rfl.apply_right
  have hm : Set.MapsTo g (insert a s) (insert a s) := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · rw [hga]; exact Set.mem_insert_of_mem _ hfx
    by_cases hyx : y = x
    · subst y; rw [hgx]; exact Set.mem_insert _ _
    · rw [hother (fun he => ha (he ▸ hy)) hyx]
      exact Set.mem_insert_of_mem _ (hf.1.mapsTo hy)
  refine ⟨(Set.toFinite _).injOn_iff_bijOn_of_mapsTo hm |>.mp g.injective.injOn, ?_⟩
  have hold {y z : α} (hy : y ∈ s) (hz : z ∈ s) : g.SameCycle y z :=
    disk_sameCycle_mono hstep (hf.2 hy hz)
  have hnew {y : α} (hy : y ∈ s) : g.SameCycle a y := by
    have hh : g.SameCycle a (f x) := by rw [← hga]; exact Equiv.Perm.SameCycle.rfl.apply_right
    exact hh.trans (hold hfx hy)
  intro y hy z hz
  rcases Set.mem_insert_iff.mp hy with hy | hy
  · rcases Set.mem_insert_iff.mp hz with hz | hz
    · rw [hy, hz]
    · rw [hy]; exact hnew hz
  · rcases Set.mem_insert_iff.mp hz with hz | hz
    · rw [hz]; exact (hnew hy).symm
    · exact hold hy hz

lemma disk_cycle_listing {α : Type*} [DecidableEq α] {f : Perm α} {s : Finset α}
    (hf : f.IsCycleOn s) {a : α} (ha : a ∈ s) :
    ∃ e : Fin s.card → α, Function.Injective e ∧ (∀ i, e i ∈ s) ∧
      (∀ x ∈ s, ∃ i, e i = x) ∧ ∀ i, e (finRotate _ i) = f (e i) := by
  let e : Fin s.card → α := fun i => (f ^ i.val) a
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  letI : NeZero s.card := ⟨hpos.ne'⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh := (hf.pow_apply_eq_pow_apply ha).mp hij
    change i.val % s.card = j.val % s.card at hh
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh
  · intro i
    exact hf.1.mapsTo.perm_pow i.val ha
  · intro x hx
    obtain ⟨m, hm, he⟩ := hf.exists_pow_eq ha hx
    exact ⟨⟨m, hm⟩, he⟩
  · intro i
    change (f ^ (finRotate s.card i).val) a = f ((f ^ i.val) a)
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    apply (hf.pow_apply_eq_pow_apply ha).mpr
    change (finRotate s.card i).val % s.card = (i.val + 1) % s.card
    rw [Nat.mod_eq_of_lt (finRotate s.card i).isLt, finRotate_apply]
    simp [Fin.val_add, Nat.add_mod]

end Laminar
