/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.VCertificate
set_option backward.isDefEq.respectTransparency false
namespace OG.L4

lemma swapSet_compl {N : ℕ} (g : Fin (2*N)) (W : Finset (Fin (2*N))) :
    swapSet g Wᶜ = (swapSet g W)ᶜ := by
  ext x
  simp only [mem_swapSet, Finset.mem_compl]

lemma trajAt_compl {N : ℕ} (gs : List (Fin (2*N))) (J : Finset (Fin (2*N))) (m : ℕ) :
    trajAt gs Jᶜ m = (trajAt gs J m)ᶜ := by
  unfold trajAt
  induction gs.drop m with
  | nil => rfl
  | cons g gs ih => simp only [List.foldr_cons, ih, swapSet_compl]

lemma facet_upper {N : ℕ} (j : Fin (2*N)) (hj : N ≤ j.val) :
    facetSet N j = (cycInterval N (j.val-N) N)ᶜ := by
  ext x
  simp only [facetSet, cycInterval, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L1.step_formula j.isLt x.isLt, L1.step_formula (by have := j.isLt; omega) x.isLt]
  have h := j.isLt
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma stage_split_shape {N : ℕ} (j : Fin N) (h t : ℕ) (hh : 1 ≤ h) (ht : t < h)
    (g : Fin (2*N)) (hg : g.val = 2*h-1-t) (hq : (succ g).val = 2*h-t)
    (W : Finset (Fin (2*N))) (comp : Bool)
    (hw : ∀ x, x ∈ W ↔ if comp then ¬ stageMem j.val h (t+1) x.val else stageMem j.val h (t+1) x.val)
    (hs : Splits W g) : h < j.val ∨ (j.val < h ∧ t < h-j.val) := by
  have hne : g ≠ succ g := by intro he; have := congrArg Fin.val he; omega
  rw [splits_iff W g hne, hw, hw, hg, hq] at hs
  cases comp <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte] at hs
  all_goals unfold stageMem at hs
  all_goals split_ifs at hs <;> omega

lemma V_staircase_candidate (N : ℕ) (hN : 3 ≤ N) (j : Fin (2*N)) (m : ℕ)
    (hm : m < (staircase N).length)
    (hsplit : Splits (trajAt (staircase N) (facetSet N j) (m+1)) (staircase N)[m]) :
    ¬ IsBasis (run (emptyMatching N) ((staircase N).take m))
      (trajAt (staircase N) (facetSet N j) (m+1)) := by
  obtain ⟨h,t,hhN,ht,rfl⟩ := staircase_decomp N m hm
  have hh : 1 ≤ h := by omega
  have hb : ∀ i, ((run (emptyMatching N) ((staircase N).take (h.choose 2))).partner i).val =
      partialPartner h 0 i.val := by
    intro i; rw [partial_start]; exact prefix_sigma N h (by omega) i
  have hp := block_partial N h hh hhN hb t (by omega)
  obtain ⟨hml,hg⟩ := staircase_lookup N h t hhN ht
  have hq : (succ (staircase N)[h.choose 2+t]).val = 2*h-t := by
    simp only [succ, hg]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases hj : j.val < N
  · let jf : Fin N := ⟨j.val,hj⟩
    have hw : ∀ x, x ∈ trajAt (staircase N) (facetSet N j) (h.choose 2+t+1) ↔
        if false then ¬ stageMem jf.val h (t+1) x.val else stageMem jf.val h (t+1) x.val := by
      intro x
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (show h.choose 2+t+1 = h.choose 2+(t+1) by omega) ▸
        staircase_trajectory_form N jf h hh hhN (t+1) (by omega) x
    exact stage_nonbasis jf h t hh hhN ht _ hp _ false hw
      (stage_split_shape jf h t hh ht _ hg hq _ false hw hsplit)
  · let jf : Fin N := ⟨j.val-N,by have := j.isLt; omega⟩
    have hw : ∀ x, x ∈ trajAt (staircase N) (facetSet N j) (h.choose 2+t+1) ↔
        if true then ¬ stageMem jf.val h (t+1) x.val else stageMem jf.val h (t+1) x.val := by
      intro x
      rw [facet_upper j (by omega), trajAt_compl, Finset.mem_compl]
      simp only [Bool.true_eq, ↓reduceIte]
      rw [show h.choose 2+t+1 = h.choose 2+(t+1) by omega,
        staircase_trajectory_form N jf h hh hhN (t+1) (by omega) x]
    exact stage_nonbasis jf h t hh hhN ht _ hp _ true hw
      (stage_split_shape jf h t hh ht _ hg hq _ true hw hsplit)

end OG.L4
