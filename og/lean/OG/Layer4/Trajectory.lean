/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import OG.Necklace

set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma mem_swapSet {N : ℕ} (g : Fin (2*N)) (W : Finset (Fin (2*N))) (x : Fin (2*N)) :
    x ∈ swapSet g W ↔ Equiv.swap g (succ g) x ∈ W := by
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [Equiv.swap_apply_self] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨Equiv.swap g (succ g) x, hx, Equiv.swap_apply_self _ _ _⟩

lemma transversal_pullback {N : ℕ} (t : Matching N) (g : Fin (2*N))
    (W : Finset (Fin (2*N))) (h : IsTransversal (exchange t g) W) :
    IsTransversal t (swapSet g W) := by
  intro x
  rw [mem_swapSet, mem_swapSet]
  have hx := h (Equiv.swap g (succ g) x)
  change (Equiv.swap g (succ g) x ∈ W ↔
    Equiv.swap g (succ g) (t.partner (Equiv.swap g (succ g) (Equiv.swap g (succ g) x))) ∉ W) at hx
  simpa only [Equiv.swap_apply_self] using hx

lemma transversal_fold {N : ℕ} (gs : List (Fin (2*N))) (t : Matching N)
    (J : Finset (Fin (2*N))) (h : IsTransversal (run t gs) J) :
    IsTransversal t (gs.foldr swapSet J) := by
  induction gs generalizing t with
  | nil => exact h
  | cons g gs ih =>
    apply transversal_pullback t g _
    exact ih (exchange t g) h

lemma top_facet_transversal {N : ℕ} (j : Fin (2*N)) :
    IsTransversal (top N) (facetSet N j) := by
  intro x
  have hx := x.isLt
  have hj := j.isLt
  simp only [facetSet, cycInterval, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L1.step_formula hj hx, L1.step_formula hj ((top N).partner x).isLt]
  simp only [top]
  split_ifs <;> omega

lemma trajectory_transversal_candidate {N : ℕ} (gs : List (Fin (2*N)))
    (htop : run (emptyMatching N) gs = top N) (j : Fin (2*N)) (m : ℕ) (hm : m ≤ gs.length) :
    IsTransversal (run (emptyMatching N) (gs.take m)) (trajAt gs (facetSet N j) m) := by
  apply transversal_fold
  have he : run (run (emptyMatching N) (gs.take m)) (gs.drop m) = top N := by
    simp only [run, ← List.foldl_append, List.take_append_drop]
    exact htop
  rw [he]
  exact top_facet_transversal j

end OG.L4
