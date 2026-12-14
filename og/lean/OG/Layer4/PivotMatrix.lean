/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowElimination
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def pivotMove {N : ℕ} (m : GridMove N) : GridMove N :=
  if hs : m.spike=true then sameEdge m
  else if hc : m.c+1 < m.p then
    moveS N m.p m.c m.hp (move_bounds m).1
      (by have hh := moveE_bounds m (by cases hh : m.spike <;> simp_all); unfold mu; omega)
  else m

lemma pivotMove_involutive {N : ℕ} : Function.Involutive (@pivotMove N) := by
  intro m
  have hp := m.hp
  cases hs : m.spike
  · have hh := moveE_bounds m hs
    by_cases hc : m.c+1 < m.p
    · simp only [pivotMove,hs,Bool.false_eq_true,↓reduceDIte,hc]
      simp only [moveS,↓reduceDIte,sameEdge,moveE]
      apply GridMove.ext <;> dsimp only <;> (first | exact hs.symm | rfl)
    · simp only [pivotMove,hs,Bool.false_eq_true,↓reduceDIte,hc]
  · have hh := moveS_bounds m hs
    have hc : m.c+1 < m.p := by unfold mu at hh; omega
    simp only [pivotMove,hs,↓reduceDIte,sameEdge,hs,moveE,Bool.false_eq_true,hc]
    apply GridMove.ext <;> dsimp only [moveS] <;> (first | exact hs.symm | rfl)

def pivotEquiv (N : ℕ) : GridMove N ≃ GridMove N :=
  ⟨pivotMove,pivotMove,pivotMove_involutive,pivotMove_involutive⟩

def pivotEntries {N : ℕ} : Matrix (GridMove N) (GridMove N) ℤ := fun r m =>
  if r.c=m.c then
    if r.spike then if m.spike=true ∧ r.p=m.p then 2 else 0
    else if m.spike then if m.p=r.p then 1 else 0
    else if m.p=m.c+1 then if r.p=m.p then 1 else 0
    else (if m.p=r.p+1 then 1 else 0)-(if m.p=r.p then 1 else 0)
  else 0

set_option maxHeartbeats 1200000 in
lemma pivot_entries {N : ℕ} (r m : GridMove N) : finalRows r (pivotMove m)=pivotEntries r m := by
  have hr := r.bounds
  have hm := m.bounds
  have hp := r.hp
  have hq := m.hp
  cases hs : r.spike <;> cases ht : m.spike
  all_goals simp only [pivotMove,sameEdge,finalRows,differenceRows,pivotEntries,hs,ht,
    Bool.false_eq_true,↓reduceIte,↓reduceDIte] at hr hm ⊢
  all_goals try simp only [mu] at *
  all_goals split_ifs <;> (try simp only [hs,ht,moveE,moveS,Bool.false_eq_true,Bool.true_eq_false,
    true_and,false_and,and_true,and_false,not_true_eq_false,not_false_eq_true,↓reduceIte,↓reduceDIte] at *) <;> omega

lemma pivot_diagonal {N : ℕ} (m : GridMove N) :
    pivotEntries m m=if m.spike then 2 else if m.p=m.c+1 then 1 else -1 := by
  unfold pivotEntries
  cases hs : m.spike <;> simp [hs]

lemma pivot_upper {N : ℕ} (r m : GridMove N) (h : movePos m < movePos r) : pivotEntries r m=0 := by
  have hr := r.bounds
  have hm := m.bounds
  have hp := r.hp
  have hq := m.hp
  by_cases hlevel : r.c=m.c
  · unfold movePos at h
    rw [← hlevel] at h
    cases hs : r.spike <;> cases ht : m.spike
    all_goals simp only [hs,ht,Bool.false_eq_true,↓reduceIte,mu] at hr hm
    all_goals simp only [hs,ht,Bool.false_eq_true,↓reduceIte] at h
    all_goals simp only [pivotEntries,hs,ht,hlevel,Bool.false_eq_true,false_and,true_and,↓reduceIte]
    all_goals split_ifs
    all_goals first
    | omega
    | rfl
    | (have hpm : m.p=r.p := by omega
       rw [hpm] at h
       simp only [posE,posS] at h
       omega)
    | (have hpm : m.p=r.p+1 := by omega
       rw [hpm,posE_step_p] at h
       omega)
  · simp [pivotEntries,hlevel]

lemma finalRows_det {N : ℕ} (hN : 3 ≤ N) : (@finalRows N).det=(@levelIncidence N).det := by
  have hE := det_rowChange (@edgeCoeff N) edgePred movePos (movePos_injective hN) edgePred_rank
  have hS := det_rowChange_up (@suffixCoeff N) suffixNext movePos (movePos_injective hN) suffixNext_rank
  have hA := det_rowChange (@addCoeff N) sameEdge movePos (movePos_injective hN) sameEdge_rank
  rw [← finalRows_eq,Matrix.det_mul,hA,one_mul,← normalizedRows_eq,
    Matrix.det_mul,hS,one_mul,Matrix.det_mul,hE,one_mul]

end OG.L4
