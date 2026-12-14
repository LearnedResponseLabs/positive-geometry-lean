/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellDefs

/-! Algebraic ports from an earlier Apache-2.0 formalization in the same project.
Statements, signs and finite-set conventions
are preserved. These ports alone do not identify geometric split pairs. -/
namespace Laminar
open scoped BigOperators

def sameSidePairs {α : Type*} [DecidableEq α] (P Q : Finset α) : Finset (Finset α) :=
  P.powersetCard 2 ∪ Q.powersetCard 2

theorem circuit_separation (a b u v : ℝ) (ha : a ≠ 0) (_hb : b ≠ 0)
    (hu : u ≠ 0) (hdep : a * u + b * v = 0) :
    (u * v < 0 ↔ 0 < a * b) := by
  have hv : v ≠ 0 := by
    intro h
    simp only [h, mul_zero, add_zero] at hdep
    exact (mul_ne_zero ha hu) hdep
  have heq : (a * b) * (u * v) = -(a * u) ^ 2 := by
    calc
      (a * b) * (u * v) = (a * u) * (b * v) := by ring
      _ = (a * u) * (-(a * u)) := by rw [show b * v = -(a * u) by linarith]
      _ = -(a * u) ^ 2 := by ring
  have hneg : (a * b) * (u * v) < 0 := by
    rw [heq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero ha hu))
  constructor
  · intro h
    rcases mul_neg_iff.mp hneg with h' | h'
    · exact h'.1
    · linarith [h'.2]
  · intro h
    rcases mul_neg_iff.mp hneg with h' | h'
    · exact h'.2
    · linarith [h'.1]

theorem circuit_pair_count {α : Type*} [inst : DecidableEq α] (P Q : Finset α)
    (hPQ : Disjoint P Q) :
    (sameSidePairs P Q).card = P.card.choose 2 + Q.card.choose 2 := by
  have hd : Disjoint (P.powersetCard 2) (Q.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨hsP, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨hsQ, _⟩ := Finset.mem_powersetCard.mp ht
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      exact Finset.disjoint_left.mp hPQ (hsP hx) (hsQ hx))
    simp [he] at hs2
  simp only [sameSidePairs, Finset.card_union_of_disjoint hd, Finset.card_powersetCard]

end Laminar
