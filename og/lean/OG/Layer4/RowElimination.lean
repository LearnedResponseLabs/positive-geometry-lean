/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.LeadingElimination
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def edgePred {N : ℕ} (m : GridMove N) : GridMove N :=
  if h : m.spike=false ∧ m.c+1 < m.p then
    moveE N (m.p-1) m.c (by omega) (by have := (moveE_bounds m h.1).1; omega)
      (by have := (moveE_bounds m h.1).2; omega)
  else m

def edgeCoeff {N : ℕ} (m : GridMove N) : ℤ := if m.spike=false ∧ m.c+1 < m.p then -1 else 0

def suffixNext {N : ℕ} (m : GridMove N) : GridMove N :=
  if h : m.spike=true ∧ m.p+m.c+1 < N then
    moveS N (m.p+1) m.c (by have := m.hp; omega) (by omega)
      (by have := (moveS_bounds m h.1).2; unfold mu at *; omega)
  else m

def suffixCoeff {N : ℕ} (m : GridMove N) : ℤ := if m.spike=true ∧ m.p+m.c+1 < N then -1 else 0

def sameEdge {N : ℕ} (m : GridMove N) : GridMove N :=
  if h : m.spike=true then
    moveE N m.p m.c m.hp (by have := (moveS_bounds m h).2; unfold mu at *; omega)
      (by have := (moveS_bounds m h).2; unfold mu at *; omega)
  else m

def addCoeff {N : ℕ} (m : GridMove N) : ℤ := if m.spike then 1 else 0

lemma edgePred_rank {N : ℕ} (m : GridMove N) (ha : edgeCoeff m ≠ 0) : movePos (edgePred m)<movePos m := by
  have hh : m.spike=false ∧ m.c+1 < m.p := by by_contra hn; simp [edgeCoeff,hn] at ha
  rw [edgePred,dif_pos hh]
  simp only [movePos,moveE,hh.1,Bool.false_eq_true,↓reduceIte]
  have hv := posE_step_p (m.p-1) m.c
  rw [show m.p-1+1=m.p by omega] at hv
  omega

lemma suffixNext_rank {N : ℕ} (m : GridMove N) (ha : suffixCoeff m ≠ 0) : movePos m<movePos (suffixNext m) := by
  have hh : m.spike=true ∧ m.p+m.c+1 < N := by by_contra hn; simp [suffixCoeff,hn] at ha
  rw [suffixNext,dif_pos hh]
  simp only [movePos,moveS,hh.1,↓reduceIte]
  have hp := m.hp
  have hv := posS_step_p m.p m.c
  omega

lemma sameEdge_rank {N : ℕ} (m : GridMove N) (ha : addCoeff m ≠ 0) : movePos (sameEdge m)<movePos m := by
  have hs : m.spike=true := by by_contra hn; simp [addCoeff,hn] at ha
  rw [sameEdge,dif_pos hs]
  simp only [movePos,moveE,hs,Bool.false_eq_true,↓reduceIte]
  unfold posE posS
  omega

def differenceRows {N : ℕ} : Matrix (GridMove N) (GridMove N) ℤ := fun r m =>
  if r.c=m.c then
    if m.spike then
      if r.spike then (if m.p=r.p then 1 else 0)-(if m.p=r.p+1 then 1 else 0)
      else (if m.p=r.p+1 then 1 else 0)-(if m.p=r.p then 1 else 0)
    else if m.p=r.p then 1 else 0
  else 0

set_option maxHeartbeats 1200000 in
lemma edge_difference {N : ℕ} (r m : GridMove N) :
    levelIncidence r m+edgeCoeff r*levelIncidence (edgePred r) m =
      if r.spike then levelIncidence r m else differenceRows r m := by
  have hr := r.bounds
  have hm := m.bounds
  have hp := r.hp
  have hq := m.hp
  cases hs : r.spike <;> cases ht : m.spike
  all_goals simp only [edgeCoeff,edgePred,levelIncidence,differenceRows,hs,ht,
    Bool.false_eq_true,true_and,false_and,↓reduceIte,↓reduceDIte] at *
  all_goals try simp only [mu] at *
  all_goals split_ifs <;> (try simp_all [moveE,moveS]) <;> omega

set_option maxHeartbeats 1200000 in
lemma suffix_difference {N : ℕ} (r m : GridMove N) :
    levelIncidence r m+suffixCoeff r*levelIncidence (suffixNext r) m =
      if r.spike then differenceRows r m else levelIncidence r m := by
  have hr := r.bounds
  have hm := m.bounds
  have hp := r.hp
  have hq := m.hp
  cases hs : r.spike <;> cases ht : m.spike
  all_goals simp only [suffixCoeff,suffixNext,levelIncidence,differenceRows,hs,ht,
    Bool.false_eq_true,true_and,false_and,↓reduceIte,↓reduceDIte] at *
  all_goals try simp only [mu] at *
  all_goals split_ifs <;> (try simp_all [moveE,moveS]) <;> omega

def finalRows {N : ℕ} : Matrix (GridMove N) (GridMove N) ℤ := fun r m =>
  if r.spike then
    if r.c=m.c ∧ m.spike=false ∧ m.p=r.p then 2 else 0
  else differenceRows r m

lemma add_difference {N : ℕ} (r m : GridMove N) :
    differenceRows r m+addCoeff r*differenceRows (sameEdge r) m=finalRows r m := by
  cases hs : r.spike <;> cases ht : m.spike
  all_goals simp only [addCoeff,sameEdge,differenceRows,finalRows,hs,ht,Bool.false_eq_true,↓reduceIte,↓reduceDIte]
  all_goals split_ifs <;> (try simp_all [moveE,moveS]) <;> omega

lemma suffix_preserves_kind {N : ℕ} (r : GridMove N) : (suffixNext r).spike=r.spike := by
  unfold suffixNext
  split_ifs with hh
  · simp [moveS,hh.1]
  · rfl

lemma normalizedRows_eq {N : ℕ} :
    rowChange (@suffixCoeff N) suffixNext * (rowChange edgeCoeff edgePred * (show Matrix (GridMove N) (GridMove N) ℤ from levelIncidence)) = differenceRows := by
  ext r m
  simp only [rowChange_mul,edge_difference]
  rw [suffix_preserves_kind]
  cases hs : r.spike
  · simp [hs,suffixCoeff]
  · simpa [hs] using suffix_difference r m

lemma finalRows_eq {N : ℕ} : rowChange (@addCoeff N) sameEdge * (show Matrix (GridMove N) (GridMove N) ℤ from differenceRows) = finalRows := by
  ext r m
  rw [rowChange_mul,add_difference]

end OG.L4
