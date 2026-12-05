-- SPDX-License-Identifier: Apache-2.0
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

namespace LuceCycles.Tier2

open Equiv Equiv.Perm

theorem orbit_step {α : Type*} (π : Perm α) (a : α) (r : ℕ) :
    (π ^ (r + 1)) a = π ((π ^ r) a) := by
  rw [pow_succ', mul_apply]

theorem orbit_period {α : Type*} {π : Perm α} {a : α} {m : ℕ} (h : (π ^ m) a = a)
    (r : ℕ) : (π ^ (r + m)) a = (π ^ r) a := by
  rw [pow_add, mul_apply, h]

theorem first_positive_hit {α : Type*} [Finite α] (π : Perm α) (a : α)
    (P : α → Prop) (ha : P a) :
    ∃ m : ℕ, 0 < m ∧ P ((π ^ m) a) ∧ ∀ r : ℕ, 0 < r → r < m → ¬ P ((π ^ r) a) := by
  classical
  have ex : ∃ m : ℕ, 0 < m ∧ P ((π ^ m) a) := by
    obtain ⟨j, hj, _, h⟩ := (SameCycle.refl π a).exists_pow_eq''
    exact ⟨j, hj, by rw [h]; exact ha⟩
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun r hr hlt hp =>
    Nat.find_min ex hlt ⟨hr, hp⟩⟩

theorem not_sameCycle_of_return {α : Type*} [Finite α] {π : Perm α} {a b : α}
    (hab : a ≠ b) {m : ℕ} (hm : 0 < m) (hret : (π ^ m) a = a)
    (havoid : ∀ r : ℕ, 0 < r → r < m → (π ^ r) a ≠ b) :
    ¬ π.SameCycle a b := by
  classical
  intro h
  have ex : ∃ r : ℕ, (π ^ r) a = b := h.exists_nat_pow_eq
  have hr : (π ^ Nat.find ex) a = b := Nat.find_spec ex
  have hp : 0 < Nat.find ex := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero, one_apply] at hr
    exact hab hr
  have hlt : Nat.find ex < m := by
    by_contra! hle
    have hsmall : Nat.find ex - m < Nat.find ex := by omega
    apply Nat.find_min ex hsmall
    rw [← orbit_period hret, Nat.sub_add_cancel hle]
    exact hr
  exact havoid _ hp hlt hr

theorem swap_mul_right_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (π : Perm α) {a b : α} (hab : a ≠ b) :
    (π * swap a b).SameCycle a b ↔ ¬ π.SameCycle a b := by
  let τ := π * swap a b
  obtain ⟨m, hm, hhit, havoid⟩ :=
    first_positive_hit π b (fun x => x = a ∨ x = b) (Or.inr rfl)
  have hagree : ∀ r : ℕ, 0 < r → r ≤ m → (τ ^ r) a = (π ^ r) b := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro _ hle
      rw [orbit_step, orbit_step]
      by_cases hzero : r = 0
      · subst r
        simp [τ, mul_apply]
      · rw [ih (Nat.pos_of_ne_zero hzero) (by omega)]
        have hav := havoid r (Nat.pos_of_ne_zero hzero) (by omega)
        change π (swap a b ((π ^ r) b)) = _
        rw [swap_apply_of_ne_of_ne (fun h => hav (Or.inl h)) (fun h => hav (Or.inr h))]
  change τ.SameCycle a b ↔ _
  rcases hhit with hhit | hhit
  · have hπ : π.SameCycle a b := SameCycle.symm ⟨(m : ℤ), by rw [zpow_natCast, hhit]⟩
    have hτ : ¬ τ.SameCycle a b :=
      not_sameCycle_of_return hab hm ((hagree m hm le_rfl).trans hhit)
        (fun r hr hlt hb => havoid r hr hlt (Or.inr ((hagree r hr hlt.le).symm.trans hb)))
    simp [hπ, hτ]
  · have hπ : ¬ π.SameCycle a b := fun h =>
      not_sameCycle_of_return hab.symm hm hhit
        (fun r hr hlt ha => havoid r hr hlt (Or.inl ha)) h.symm
    have hτ : τ.SameCycle a b := ⟨(m : ℤ), by rw [zpow_natCast, hagree m hm le_rfl, hhit]⟩
    simp [hπ, hτ]

end LuceCycles.Tier2
