/- SPDX-License-Identifier: Apache-2.0
   Proof candidate controls, porting seven earlier witnesses and adding three controls. -/
import OG.Layer4Defs
import Mathlib.Tactic

open OG
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma pilot_exchange_partner_control :
    ¬ ∀ (t : Matching 1) (g : Fin 2), ¬ crosses g (t.partner g) (succ g) (t.partner (succ g)) →
      xing (exchange t g) = xing t + 1 := by
  intro h
  have := h (emptyMatching 1) 0 (by unfold crosses; decide)
  revert this
  decide

lemma pilot_staircase_swap_control :
    ¬ Legal (run (emptyMatching 3) (toGaps 3 [1])) (⟨2, by omega⟩ : Fin 6) := by
  decide

lemma pilot_V_after_control : ∃ (j : Fin 6) (m : ℕ) (hm : m < (staircase 3).length),
    Splits (trajAt (staircase 3) (facetSet 3 j) (m + 1)) (staircase 3)[m] ∧
    IsBasis (run (emptyMatching 3) ((staircase 3).take (m + 1))) (trajAt (staircase 3) (facetSet 3 j) (m + 1)) :=
  ⟨0, 0, by decide, by decide⟩

lemma pilot_V_arbitrary_control : ∃ (g : Fin (2 * 3)) (W : Finset (Fin (2 * 3))),
    Legal (exchange (top 3) g) g ∧ IsTransversal (top 3) W ∧ Splits W g ∧ IsBasis (exchange (top 3) g) W :=
  ⟨0, {0, 2, 4}, by decide⟩

lemma pilot_cj_shift_control : cValue (staircase 4) (cycInterval 4 0 4) ≠ (pairCount 4 ⟨1, by omega⟩ : ℤ) := by
  decide

lemma pilot_consecutive_linear_control :
    ∃ (e : Fin (buildGraph 3 (toGaps 3 [5])).edgeCount) (a b : Fin 3),
      ((buildGraph 3 (toGaps 3 [5])).ends e).1 = (buildGraph 3 (toGaps 3 [5])).boundary a ∧
      ((buildGraph 3 (toGaps 3 [5])).ends e).2 = (buildGraph 3 (toGaps 3 [5])).boundary b ∧
      b.val ≠ a.val + 1 ∧ a.val ≠ b.val + 1 := by
  decide

lemma pilot_transversal_top_control : ¬ IsTransversal (run (emptyMatching 2) []) (facetSet 2 0) := by
  decide


lemma pilot_leading_level0_control : (leadingMatrixLevel0 4).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (⟨5, by decide⟩ : Fin (Nat.choose 4 2))
  intro i
  fin_cases i <;> decide

lemma pilot_prefix_bridge_control :
    ∃ e : Fin (buildGraph 4 ((staircase 4).take 4)).edgeCount,
      IsBridge (buildGraph 4 ((staircase 4).take 4)) e ∧
      ¬ ∃ k : Fin 4, (((buildGraph 4 ((staircase 4).take 4)).ends e).1 =
            (buildGraph 4 ((staircase 4).take 4)).boundary k ∨
          ((buildGraph 4 ((staircase 4).take 4)).ends e).2 = (buildGraph 4 ((staircase 4).take 4)).boundary k) ∧
        degree (buildGraph 4 ((staircase 4).take 4)) ((buildGraph 4 ((staircase 4).take 4)).boundary k) = 1 := by
  let G := buildGraph 4 ((staircase 4).take 4)
  let e : Fin G.edgeCount := ⟨1, by decide⟩
  let P : Fin G.vertexCount → Prop := fun v => v.val = 0 ∨ v.val = 1 ∨ v.val = 4
  have stable : ∀ x y : Fin G.vertexCount,
      (∃ f : Fin G.edgeCount, f ≠ e ∧ (G.ends f = (x,y) ∨ G.ends f = (y,x))) →
      P x → P y := by decide
  have inv {x y : Fin G.vertexCount} (h : ReachWithout G e x y) : P x → P y := by
    induction h with
    | refl => exact id
    | tail hxy hyz ih => exact (stable _ _ hyz) ∘ ih
  refine ⟨e, ?_, ?_⟩
  · intro h
    exact (by decide : ¬ P (G.ends e).2) (inv h (by decide))
  · decide

lemma pilot_Z_monomials_loop_control :
    Z (buildGraph 1 (toGaps 1 [1])) ((∅ : Finset (Fin 1)).image (buildGraph 1 (toGaps 1 [1])).boundary) ≠
      zFormula 1 (toGaps 1 [1]) ∅ := by
  classical
  let G := buildGraph 1 (toGaps 1 [1])
  have hu : (Finset.univ : Finset (Fin G.edgeCount)) = {⟨0, by decide⟩} := by decide
  have ht : (Finset.univ : Finset (Finset (Fin G.edgeCount))) = {∅, {⟨0, by decide⟩}} := by decide
  have hv : (Finset.univ : Finset (Fin G.vertexCount)) = {⟨0, by decide⟩} := by decide
  intro he
  have hh := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) he
  norm_num [Z, zFormula, hu, ht, hv, oddVertices, labelsOdd, edgePair, spikeLabel,
    G, buildGraph, buildState, startState, stepState, toGaps] at hh
  revert hh
  decide

end OG.L4
