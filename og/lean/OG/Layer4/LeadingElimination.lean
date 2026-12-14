/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowSupport
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma posE_step_p (p c : ℕ) : posE (p+1) c=posE p c+(p+c) := by
  unfold posE
  rw [show p+1+c=(p+c)+1 by omega,Nat.choose_succ_succ]
  simp only [Nat.choose_one_right,show Nat.succ 1=2 from rfl]
  omega
lemma posS_step_p (p c : ℕ) : posS (p+1) c=posS p c+(p+c) := by
  unfold posS
  rw [show p+1+c=(p+c)+1 by omega,Nat.choose_succ_succ]
  simp only [Nat.choose_one_right,show Nat.succ 1=2 from rfl]
  omega
lemma posS_step_c (p c : ℕ) : posS p (c+1)=posS p c+(p+c)+2 := by
  unfold posS
  rw [show p+(c+1)=(p+c)+1 by omega,Nat.choose_succ_succ]
  simp only [Nat.choose_one_right,show Nat.succ 1=2 from rfl]
  omega

lemma moveRow_level {N : ℕ} (m : GridMove N) : min (mu N (moveRow m).k) (mu N (moveRow m).l)=m.c := by
  rw [pair_level]
  have hp := m.hp
  cases hs : m.spike
  · have hh := moveE_bounds m hs
    simp only [moveRow,hs,Bool.false_eq_true,↓reduceDIte]
    omega
  · have hh := moveS_bounds m hs
    simp only [moveRow,hs,↓reduceDIte]
    unfold mu at hh
    omega

def spikePred {N : ℕ} (m : GridMove N) : GridMove N :=
  if h : m.spike=true ∧ 0 < m.c then
    moveS N m.p (m.c-1) m.hp (moveS_bounds m h.1).1 (by have := (moveS_bounds m h.1).2; omega)
  else m

def spikeCoeff {N : ℕ} (m : GridMove N) : ℤ := if m.spike=true ∧ 0 < m.c then -1 else 0

lemma spikePred_rank {N : ℕ} (m : GridMove N) (ha : spikeCoeff m ≠ 0) : movePos (spikePred m)<movePos m := by
  have hh : m.spike=true ∧ 0 < m.c := by
    by_contra hn
    simp [spikeCoeff,hn] at ha
  have hp := m.hp
  rw [spikePred,dif_pos hh]
  simp only [movePos,moveS,hh.1,↓reduceIte]
  have hv := posS_step_c m.p (m.c-1)
  rw [show m.c-1+1=m.c by omega] at hv
  omega

lemma mul_rowChange_transpose {I J : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (pred : I → I) (M : Matrix J I ℤ) (i : J) (j : I) :
    (M*(rowChange a pred).transpose) i j=M i j+a j*M i (pred j) := by
  have hh := rowChange_mul a pred M.transpose j i
  change ((rowChange a pred*M.transpose).transpose) i j = _ at hh
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at hh
  exact hh

def pathMatrix {N : ℕ} : Matrix (GridPair N) (GridMove N) ℤ := fun r m =>
  if m.spike then
    if (m.p=r.k ∨ m.p=r.l) ∧ min (mu N r.k) (mu N r.l) ≤ m.c then 1 else 0
  else if r.k ≤ m.p ∧ m.p < r.l ∧ m.c=min (mu N r.k) (mu N r.l) then 1 else 0

def levelPathMatrix {N : ℕ} : Matrix (GridPair N) (GridMove N) ℤ := fun r m =>
  if m.c=min (mu N r.k) (mu N r.l) then
    if m.spike then if m.p=r.k ∨ m.p=r.l then 1 else 0
    else if r.k ≤ m.p ∧ m.p < r.l then 1 else 0
  else 0

lemma pathMatrix_column {N : ℕ} (r : GridPair N) (m : GridMove N) :
    pathMatrix r m+spikeCoeff m*pathMatrix r (spikePred m)=levelPathMatrix r m := by
  have hp := m.hp
  cases hs : m.spike
  · simp only [spikeCoeff,spikePred,hs,Bool.false_eq_true,false_and,↓reduceIte,↓reduceDIte,
      zero_mul,add_zero,pathMatrix,levelPathMatrix]
    split_ifs <;> omega
  · by_cases hc : 0 < m.c
    · simp only [spikeCoeff,spikePred,hs,hc,true_and,↓reduceIte,↓reduceDIte,
        pathMatrix,moveS,levelPathMatrix]
      split_ifs <;> omega
    · have hz : m.c=0 := by omega
      simp only [spikeCoeff,spikePred,hs,hc,and_false,↓reduceIte,↓reduceDIte,zero_mul,add_zero,
        pathMatrix,levelPathMatrix,hz]
      split_ifs <;> omega

lemma pathMatrix_mem {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) (m : GridMove N) :
    (if movePos m ∈ rowSupport N r.k r.l then (1 : ℤ) else 0)=pathMatrix r m := by
  simp only [mem_rowSupport_move hN]
  unfold pathMatrix
  cases m.spike <;> simp

def levelIncidence {N : ℕ} : Matrix (GridMove N) (GridMove N) ℤ := fun r m =>
  if r.c=m.c then
    if m.spike then
      if (if r.spike then m.p=r.p else m.p=r.p+1) then 1 else 0
    else if (if r.spike then r.p ≤ m.p else m.p ≤ r.p) then 1 else 0
  else 0

lemma levelPath_incidence {N : ℕ} (r m : GridMove N) : levelPathMatrix (moveRow r) m=levelIncidence r m := by
  have hr := r.bounds
  have hm := m.bounds
  have hp := r.hp
  have hq := m.hp
  unfold levelPathMatrix levelIncidence
  rw [show min (mu N (moveRow r).k) (mu N (moveRow r).l)=r.c from moveRow_level r]
  cases hs : r.spike <;> cases ht : m.spike
  all_goals simp only [moveRow,hs,ht,Bool.false_eq_true,↓reduceIte,↓reduceDIte] at *
  all_goals try simp only [mu] at *
  all_goals split_ifs <;> omega

end OG.L4
