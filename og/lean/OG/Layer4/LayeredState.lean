/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RecordSum
import OG.Layer4.FlowGraph
set_option backward.isDefEq.respectTransparency false
open BigOperators
namespace OG.L4

def vertexId (N p c : ℕ) : ℕ := if c = 0 then p-1 else N+vCount (p+c-1)+(c-1)

def levelAt (h t p : ℕ) : ℕ :=
  min (h-p) (p-1) + if p ≤ h ∧ 2*(h-p)+1 < t then 1 else 0

lemma vCount_succ (h : ℕ) : vCount (h+1) = vCount h+h/2 := by
  rw [vCount_blocks,vCount_blocks,Finset.sum_range_succ]

lemma levelAt_zero (h p : ℕ) : levelAt h 0 p = mu h p := by simp [levelAt,mu]

lemma levelAt_end (h p : ℕ) (hp : 1 ≤ p) : levelAt h h p = mu (h+1) p := by
  unfold levelAt mu
  split_ifs <;> omega

lemma prefix_state_step {N : ℕ} (gs : List (Fin (2*N))) (m : ℕ) (hm : m < gs.length) :
    buildState N (gs.take (m+1)) = stepState (buildState N (gs.take m)) gs[m] := by
  rw [List.take_succ_eq_append_getElem hm,buildState_append]

lemma levelAt_edge (h t p : ℕ) (ht : t < h) (he : t%2=0) :
    levelAt h (t+1) p = levelAt h t p := by
  unfold levelAt
  split_ifs <;> omega

lemma levelAt_spike_other (h t p : ℕ) (ht : t < h) (he : t%2=1) (hp : p ≠ h-t/2) :
    levelAt h (t+1) p = levelAt h t p := by
  unfold levelAt
  split_ifs <;> omega

lemma levelAt_spike_self (h t : ℕ) (ht : t < h) (he : t%2=1) :
    levelAt h t (h-t/2) = t/2 ∧ levelAt h (t+1) (h-t/2) = t/2+1 := by
  unfold levelAt
  split_ifs <;> omega

lemma block_state (N h : ℕ) (hh : 1 ≤ h) (hhN : h < N)
    (hstart : (buildState N ((staircase N).take (h.choose 2))).vertexCount = N+vCount h ∧
      ∀ k : Fin N, (buildState N ((staircase N).take (h.choose 2))).bd k = vertexId N (k.val+1) (mu h (k.val+1)))
    (t : ℕ) (ht : t ≤ h) :
    (buildState N ((staircase N).take (h.choose 2+t))).vertexCount = N+vCount h+t/2 ∧
      ∀ k : Fin N, (buildState N ((staircase N).take (h.choose 2+t))).bd k =
        vertexId N (k.val+1) (levelAt h t (k.val+1)) := by
  induction t with
  | zero => simpa only [Nat.add_zero,Nat.zero_div,levelAt_zero] using hstart
  | succ t ih =>
    have ht' : t < h := by omega
    obtain ⟨hm,hg⟩ := staircase_lookup N h t hhN ht'
    have hi := ih (by omega)
    rw [show h.choose 2+(t+1) = (h.choose 2+t)+1 by omega,prefix_state_step _ _ hm]
    by_cases he : t%2=0
    · have hgo : ¬ ((staircase N)[h.choose 2+t]).val%2=0 := by rw [hg]; omega
      simp only [stepState,if_neg hgo]
      constructor
      · rw [hi.1]; omega
      · intro k
        rw [hi.2,levelAt_edge h t (k.val+1) ht' he]
    · have he1 : t%2=1 := by omega
      have hgo : ((staircase N)[h.choose 2+t]).val%2=0 := by rw [hg]; omega
      let p : Fin N := ⟨((staircase N)[h.choose 2+t]).val/2,by have := ((staircase N)[h.choose 2+t]).isLt; omega⟩
      have hpv : p.val+1 = h-t/2 := by dsimp [p]; rw [hg]; omega
      simp only [stepState,if_pos hgo]
      constructor
      · rw [hi.1]; omega
      · intro k
        change Function.update _ p _ k = _
        by_cases hkp : k = p
        · subst k
          rw [Function.update_self,hi.1,hpv,(levelAt_spike_self h t ht' he1).2]
          unfold vertexId
          rw [if_neg (by omega)]
          have heq : h-t/2+(t/2+1)-1 = h := by omega
          rw [heq]
          omega
        · rw [Function.update_of_ne hkp,hi.2,levelAt_spike_other h t (k.val+1) ht' he1]
          intro heq
          apply hkp
          apply Fin.ext
          omega

lemma staircase_state_start (N h : ℕ) (hhN : h ≤ N) :
    (buildState N ((staircase N).take (h.choose 2))).vertexCount = N+vCount h ∧
      ∀ k : Fin N, (buildState N ((staircase N).take (h.choose 2))).bd k = vertexId N (k.val+1) (mu h (k.val+1)) := by
  induction h with
  | zero => simp [buildState,startState,vCount,mu,vertexId]
  | succ h ih =>
    by_cases hz : h = 0
    · subst h; simp [buildState,startState,vCount,mu,vertexId]
    · have heq : (h+1).choose 2 = h.choose 2+h := by simp [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]
      have hb := block_state N h (by omega) (by omega) (ih (by omega)) h (le_refl _)
      rw [heq]
      constructor
      · rw [hb.1,vCount_succ]; omega
      · intro k; rw [hb.2,levelAt_end h (k.val+1) (by omega)]

lemma staircase_boundary_id (N : ℕ) (k : Fin N) :
    ((buildGraph N (staircase N)).boundary k).val = vertexId N (k.val+1) (mu N (k.val+1)) := by
  rw [build_boundary_val]
  have hs := (staircase_state_start N N (le_refl _)).2 k
  rw [← staircase_length,List.take_length] at hs
  exact hs

end OG.L4
