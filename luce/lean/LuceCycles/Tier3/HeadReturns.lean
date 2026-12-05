-- SPDX-License-Identifier: Apache-2.0
import LuceCycles.Defs.WindowPaths
import LuceCycles.Tier2.Orbit

open Equiv Equiv.Perm

namespace LuceCycles.Tier3

private theorem cycle_return_within {n : ℕ} (σ : Perm (Fin n)) (s : Fin n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (σ ^ m) s = s := by
  by_cases hs : σ s = s
  · exact ⟨1, by omega, by have := s.isLt; omega, hs⟩
  · let c := σ.cycleOf s
    have hc : c.IsCycle := isCycle_cycleOf σ hs
    have hd := hc.two_le_card_support
    have hn := (Finset.card_le_univ c.support).trans_eq (Fintype.card_fin n)
    refine ⟨c.support.card, by omega, hn, ?_⟩
    rw [← cycleOf_pow_apply_self σ, ← hc.orderOf, pow_orderOf_eq_one, one_apply]

private theorem find_head {n r : ℕ} {heads : Fin r → Fin n} (hinj : Function.Injective heads)
    {x : Fin n} {j : Fin r} (hx : x = heads j) :
    (List.finRange r).find? (fun h => x == heads h) = some j := by
  cases hf : (List.finRange r).find? (fun h => x == heads h) with
  | none =>
    have h := List.find?_eq_none.mp hf j (by simp)
    simp [hx] at h
  | some a =>
    have ha := (List.find?_eq_some_iff_append.mp hf).1
    simp only [beq_iff_eq] at ha
    exact congrArg some (hinj (ha.symm.trans hx))

private theorem find_head_none {n r : ℕ} {heads : Fin r → Fin n} {x : Fin n}
    (hx : x ∉ Set.range heads) : (List.finRange r).find? (fun h => x == heads h) = none := by
  apply List.find?_eq_none.mpr
  intro a _
  simpa using fun h : x = heads a => hx ⟨a, h.symm⟩

private theorem next_head_of_first {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) {i j : Fin r} {m : ℕ}
    (hm : 0 < m) (hn : m ≤ n) (hhit : (σ ^ m) (heads i) = heads j)
    (havoid : ∀ t : ℕ, 0 < t → t < m → (σ ^ t) (heads i) ∉ Set.range heads) :
    nextMarkedPath σ heads i = j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f (t : ℕ) := (List.finRange r).find? (fun h => (σ^[t + 1]) (heads i) == heads h)
  have heq : n = k + ((n - (k + 1)) + 1) := by omega
  have hlist : List.range n = List.range k ++ k :: (List.range (n - (k + 1))).map (k + · + 1) := by
    conv_lhs => rw [heq, List.range_add, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]
  have hf : (List.range n).findSome? f = some j := by
    refine List.findSome?_eq_some_iff.mpr ⟨_, k, _, hlist, ?_, ?_⟩
    · apply find_head hinj
      simpa [Equiv.Perm.coe_pow] using hhit
    · intro t ht
      apply find_head_none
      simpa [Equiv.Perm.coe_pow] using havoid (t + 1) (by omega)
        (Nat.succ_lt_succ (List.mem_range.mp ht))
  unfold nextMarkedPath
  rw [show (List.range n).findSome? _ = some j from hf]
  rfl

theorem next_head_spec {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (i : Fin r) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (σ ^ m) (heads i) = heads (nextMarkedPath σ heads i) ∧
      ∀ t : ℕ, 0 < t → t < m → (σ ^ t) (heads i) ∉ Set.range heads := by
  obtain ⟨m, hm, hhit, havoid⟩ :=
    Tier2.first_positive_hit σ (heads i) (· ∈ Set.range heads) ⟨i, rfl⟩
  obtain ⟨t, ht, htn, hret⟩ := cycle_return_within σ (heads i)
  have hmn : m ≤ n := by
    by_contra! h
    exact havoid t ht (htn.trans_lt h) ⟨i, hret.symm⟩
  obtain ⟨j, hj⟩ := hhit
  exact ⟨m, hm, hmn, by rw [next_head_of_first σ hinj hm hmn hj.symm havoid, hj],
    havoid⟩

theorem next_head_bijective {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) : Function.Bijective (nextMarkedPath σ heads) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  obtain ⟨mi, hip, _, hi, hai⟩ := next_head_spec σ hinj i
  obtain ⟨mj, hjp, _, hj, haj⟩ := next_head_spec σ hinj j
  rw [hij, ← hj] at hi
  have remove {a b : Fin r} {u v : ℕ}
      (hu : 0 < u) (huv : u ≤ v) (he : (σ ^ u) (heads a) = (σ ^ v) (heads b))
      (hv : ∀ t : ℕ, 0 < t → t < v → (σ ^ t) (heads b) ∉ Set.range heads) :
      a = b := by
    have he' : heads a = (σ ^ (v - u)) (heads b) := by
      apply (σ ^ u).injective
      rw [← mul_apply, ← pow_add, Nat.add_sub_of_le huv]
      exact he
    have huv' : u = v := by
      by_contra hn
      exact hv (v - u) (by omega) (by omega) ⟨a, he'⟩
    exact hinj (by simpa [huv'] using he')
  rcases le_total mi mj with h | h
  · exact remove hip h hi haj
  · exact (remove hjp h hi.symm hai).symm

/-- The permutation induced by the first positive return to a marked head. -/
noncomputable def headPermutation {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) : Perm (Fin r) :=
  Equiv.ofBijective _ (next_head_bijective σ hinj)

theorem sameCycle_headPermutation {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (i j : Fin r) :
    (headPermutation σ hinj).SameCycle i j ↔ σ.SameCycle (heads i) (heads j) := by
  let π := headPermutation σ hinj
  have hstep (a : Fin r) : σ.SameCycle (heads a) (heads (π a)) := by
    obtain ⟨t, _, _, h, _⟩ := next_head_spec σ hinj a
    exact ⟨(t : ℤ), by rw [zpow_natCast]; exact h⟩
  change π.SameCycle i j ↔ _
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction t with
    | zero => simpa only [pow_zero, one_apply] using (SameCycle.refl σ (heads i))
    | succ t ih => rw [Tier2.orbit_step]; exact ih.trans (hstep _)
  · intro h
    obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
    suffices walk : ∀ t : ℕ, ∀ a : Fin r, (σ ^ t) (heads a) = heads j → π.SameCycle a j by
      exact walk t i ht
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro a ha
      by_cases ht : t = 0
      · subst t
        have haj : a = j := hinj (by simpa using ha)
        subst j
        exact SameCycle.rfl
      · obtain ⟨m, hm, _, he, hav⟩ := next_head_spec σ hinj a
        have hmt : m ≤ t := by
          by_contra! hlt
          exact hav t (Nat.pos_of_ne_zero ht) hlt ⟨j, ha.symm⟩
        have hrem : (σ ^ (t - m)) (heads (π a)) = heads j := by
          change (σ ^ (t - m)) (heads (nextMarkedPath σ heads a)) = _
          rw [← he, ← mul_apply, ← pow_add, Nat.sub_add_cancel hmt]
          exact ha
        exact (sameCycle_apply_right.mpr (SameCycle.refl π a)).trans
          (ih (t - m) (by omega) (π a) hrem)

noncomputable def permuteHeads {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) : Perm (Fin n) := by
  classical
  exact τ.extendDomain (Equiv.ofInjective heads hinj)

@[simp] theorem permuteHeads_apply {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) (i : Fin r) :
    permuteHeads hinj τ (heads i) = heads (τ i) := by
  classical
  exact Perm.extendDomain_apply_image τ (Equiv.ofInjective heads hinj) i

theorem permuteHeads_off {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) {x : Fin n}
    (hx : x ∉ Set.range heads) : permuteHeads hinj τ x = x := by
  classical
  exact Perm.extendDomain_apply_not_subtype τ (Equiv.ofInjective heads hinj) hx

theorem permuteHeads_inv {n r : ℕ} {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) :
    permuteHeads hinj τ⁻¹ = (permuteHeads hinj τ)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one).2
  ext x
  by_cases hx : x ∈ Set.range heads
  · obtain ⟨a, rfl⟩ := hx
    simp [mul_apply]
  · simp [mul_apply, permuteHeads_off hinj _ hx]

/-- Rearranging the outgoing edges of the heads rearranges the first-return segments. -/
theorem headPermutation_mul {n r : ℕ} (σ : Perm (Fin n)) {heads : Fin r → Fin n}
    (hinj : Function.Injective heads) (τ : Perm (Fin r)) :
    headPermutation (σ * permuteHeads hinj τ) hinj = headPermutation σ hinj * τ := by
  apply Equiv.ext
  intro i
  let σ' := σ * permuteHeads hinj τ
  obtain ⟨m, hm, hmn, hhit, hav⟩ := next_head_spec σ hinj (τ i)
  have hagree (t : ℕ) (ht : 0 < t) (htm : t ≤ m) :
      (σ' ^ t) (heads i) = (σ ^ t) (heads (τ i)) := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [Tier2.orbit_step, Tier2.orbit_step]
      by_cases hz : t = 0
      · subst t
        simp [σ', mul_apply]
      · rw [ih (Nat.pos_of_ne_zero hz) (by omega)]
        change σ (permuteHeads hinj τ ((σ ^ t) (heads (τ i)))) = _
        rw [permuteHeads_off hinj τ (hav t (Nat.pos_of_ne_zero hz) (by omega))]
  change nextMarkedPath σ' heads i = nextMarkedPath σ heads (τ i)
  apply next_head_of_first σ' hinj hm hmn
  · exact (hagree m hm le_rfl).trans hhit
  · intro t ht hlt
    rw [hagree t ht hlt.le]
    exact hav t ht hlt

end LuceCycles.Tier3
