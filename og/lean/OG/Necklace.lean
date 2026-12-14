/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer1Defs
import Mathlib.Tactic
import Mathlib.Data.List.GetD
namespace OG.L1

@[simp] theorem encode_length {N : ℕ} (t : Matching N) : t.encode.length = 2*N := by
  simp [Matching.encode]
@[simp] theorem encode_get {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    t.encode.getD i.val 0 = (t.partner i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp [Matching.encode]

theorem step_formula {m a b : ℕ} (ha : a < m) (hb : b < m) :
    Raw.step m a b = if a ≤ b then b-a else b+m-a := by
  unfold Raw.step
  split_ifs
  · rw [show b+m-a = b-a+m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem next_val {N : ℕ} (i : Fin (2*N)) :
    (next i).val = if i.val+1 < 2*N then i.val+1 else 0 := by
  unfold next
  dsimp
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val+1 = 2*N := by omega
    simp [this]

theorem next_ne {N : ℕ} (i : Fin (2*N)) : next i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [next_val] at hv
  split_ifs at hv <;> omega

theorem self_mem_necklace {N : ℕ} (t : Matching N) (i : Fin (2*N)) : i ∈ necklace t i := by
  have hn : (t.partner i).val ≠ i.val := fun h => t.noFixed i (Fin.ext h)
  simp only [necklace, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step_formula i.isLt i.isLt, step_formula i.isLt (t.partner i).isLt]
  split_ifs <;> omega

theorem partner_not_mem_necklace {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    t.partner i ∉ necklace t i := by
  simp only [necklace, Finset.mem_filter, Finset.mem_univ, true_and, t.involutive i]
  rw [step_formula i.isLt i.isLt, step_formula i.isLt (t.partner i).isLt]
  split_ifs <;> omega

theorem necklace_transition {N : ℕ} (t : Matching N) (i : Fin (2*N)) :
    necklace t (next i) = insert (t.partner i) ((necklace t i).erase i) := by
  ext x
  have hi := i.isLt
  have hx := x.isLt
  have ht := (t.partner x).isLt
  have hinv : t.partner x = i ↔ x = t.partner i := by
    constructor
    · intro h; simpa only [t.involutive x] using congrArg t.partner h
    · intro h; rw [h, t.involutive i]
  have hinvv : (t.partner x).val = i.val ↔ x.val = (t.partner i).val := by
    simpa only [Fin.val_inj] using hinv
  simp only [necklace, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and, ← Fin.val_inj]
  rw [step_formula (next i).isLt x.isLt,
    step_formula (next i).isLt (t.partner x).isLt,
    step_formula i.isLt x.isLt, step_formula i.isLt (t.partner x).isLt, next_val]
  have hnf : x.val ≠ (t.partner x).val := fun h => t.noFixed x (Fin.ext h.symm)
  have hni : i.val ≠ (t.partner i).val := fun h => t.noFixed i (Fin.ext h.symm)
  split_ifs <;> omega

/-- Liftability means the adjacent endpoints belong to distinct chords. -/
theorem liftable_not_paired {N : ℕ} (t : Matching N) (i : Fin (2*N)) (h : liftable t i) :
    t.partner i ≠ next i := by
  have hc : Raw.stateC t.encode i.val = false := by
    simp only [liftable, Raw.liftable, Bool.and_eq_true, Bool.not_eq_true] at h
    simpa using h.1
  simp only [Raw.stateC, encode_length, encode_get, beq_eq_false_iff_ne] at hc
  exact fun he => hc (congrArg Fin.val he)

theorem adjacent_mem_necklace {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (h : t.partner i ≠ next i) : next i ∈ necklace t i := by
  have hn : t.partner (next i) ≠ i := by
    intro he
    apply h
    have hh := congrArg t.partner he
    simpa only [t.involutive (next i)] using hh.symm
  have hn' : (t.partner (next i)).val ≠ i.val := fun he => hn (Fin.ext he)
  have hnf : (t.partner (next i)).val ≠ (next i).val :=
    fun he => t.noFixed (next i) (Fin.ext he)
  have ht := (t.partner (next i)).isLt
  have hi := i.isLt
  simp only [necklace, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step_formula i.isLt (next i).isLt, step_formula i.isLt (t.partner (next i)).isLt]
  rw [next_val] at hnf ⊢
  split_ifs at * <;> omega

theorem partner_not_mem_of_mem {N : ℕ} (t : Matching N) (i x : Fin (2*N))
    (hx : x ∈ necklace t i) : t.partner x ∉ necklace t i := by
  simp only [necklace, Finset.mem_filter, Finset.mem_univ, true_and,
    t.involutive x] at hx ⊢
  omega

end OG.L1

namespace OG
open L1

theorem necklace_liftable {N : ℕ} (t : Matching N) (i : Fin (2*N))
    (hi : liftable t i) :
    i ∈ necklace t i ∧ next i ∈ necklace t i ∧
    t.partner i ∉ necklace t i ∧ t.partner (next i) ∉ necklace t i ∧
    necklace t (next i) = insert (t.partner i) ((necklace t i).erase i) ∧
    necklace t (next (next i)) =
      insert (t.partner i) (insert (t.partner (next i)) (((necklace t i).erase i).erase (next i))) := by
  have h := liftable_not_paired t i hi
  have hq := adjacent_mem_necklace t i h
  refine ⟨self_mem_necklace t i, hq, partner_not_mem_necklace t i,
    partner_not_mem_of_mem t i (next i) hq, necklace_transition t i, ?_⟩
  rw [necklace_transition t (next i), necklace_transition t i]
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  grind
end OG
#print axioms OG.necklace_liftable
