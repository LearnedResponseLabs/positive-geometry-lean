/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.RowParity
import OG.Layer4.LeadingElimination
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def weightK (N : ℕ) : ℕ := (N.choose 2)^2+1

def horizontalCost {N : ℕ} (r : GridPair N) (p c : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico r.k r.l, if j<p then weightK N+posE j c else 0

def verticalCost (N p a c : ℕ) : ℕ := ∑ d ∈ Finset.Ico a c, (weightK N+posS p d)

def horizontalRise {N : ℕ} (r : GridPair N) (p c : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico r.k r.l, if j<p then j+c+2 else 0

def verticalRise (j a c : ℕ) : ℕ := ∑ d ∈ Finset.Ico a c, (j+d)

lemma posE_step_c (p c : ℕ) : posE p (c+1)=posE p c+(p+c)+2 := by
  unfold posE
  rw [show p+(c+1)=(p+c)+1 by omega,Nat.choose_succ_succ]
  simp only [Nat.choose_one_right,show Nat.succ 1=2 from rfl]
  omega

lemma horizontalCost_step_p {N : ℕ} (r : GridPair N) (p c : ℕ) :
    horizontalCost r (p+1) c=horizontalCost r p c+
      if r.k ≤ p ∧ p < r.l then weightK N+posE p c else 0 := by
  unfold horizontalCost
  have he (j : ℕ) : (if j<p+1 then weightK N+posE j c else 0)=
      (if j<p then weightK N+posE j c else 0)+(if j=p then weightK N+posE j c else 0) := by
    split_ifs <;> omega
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_Ico]

lemma horizontalCost_step_c {N : ℕ} (r : GridPair N) (p c : ℕ) :
    horizontalCost r p (c+1)=horizontalCost r p c+horizontalRise r p c := by
  unfold horizontalCost horizontalRise
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [posE_step_c]
  split_ifs <;> omega

lemma verticalCost_step_c (N p a c : ℕ) (ha : a ≤ c) :
    verticalCost N p a (c+1)=verticalCost N p a c+(weightK N+posS p c) := by
  exact Finset.sum_Ico_succ_top ha _

lemma verticalCost_step_p (N p a c : ℕ) :
    verticalCost N (p+1) a c=verticalCost N p a c+verticalRise p a c := by
  unfold verticalCost verticalRise
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [posS_step_p]
  omega

lemma posE_verticalRise (j a c : ℕ) (ha : a ≤ c) :
    posE j c=posE j a+verticalRise j a c+2*(c-a) := by
  induction c,ha using Nat.le_induction with
  | base => simp [verticalRise]
  | succ c hc ih =>
    rw [posE_step_c,ih]
    have hr : verticalRise j a (c+1)=verticalRise j a c+(j+c) := Finset.sum_Ico_succ_top hc _
    rw [hr]
    omega

lemma verticalRise_lower (j a c : ℕ) (hj : 1 ≤ j) : c-a ≤ verticalRise j a c := by
  calc
    c-a=(Finset.Ico a c).card := (Nat.card_Ico _ _).symm
    _ = ∑ d ∈ Finset.Ico a c, 1 := Finset.card_eq_sum_ones _
    _ ≤ _ := Finset.sum_le_sum (fun d hd => by omega)

lemma horizontalRise_bound {N : ℕ} (r : GridPair N) (p c : ℕ) (hc : c < N) :
    horizontalRise r p c ≤ 2*N^2 := by
  have hl := r.hl
  calc
    _ ≤ ∑ j ∈ Finset.Ico r.k r.l, 2*N := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_Ico.mp hj
      split_ifs <;> omega
    _ = (r.l-r.k)*(2*N) := by simp
    _ ≤ 2*N^2 := by
      have hh : r.l-r.k ≤ N := by omega
      nlinarith

lemma choose_ge_rank (N : ℕ) (hN : 3 ≤ N) : N ≤ N.choose 2 := by
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have hs : N-1+1=N := by omega
  nlinarith

lemma weightK_bounds (N : ℕ) (hN : 3 ≤ N) : N < weightK N ∧ N.choose 2 < weightK N := by
  have he := choose_ge_rank N hN
  unfold weightK
  constructor <;> nlinarith

lemma weightK_large (N : ℕ) (hN : 4 ≤ N) : 2*N^2+N < weightK N := by
  by_cases he : N=4
  · subst N; decide
  · have h5 : 5 ≤ N := by omega
    have hh : 2*N ≤ N.choose 2 := by
      rw [Nat.choose_two_right]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have hs : N-1+1=N := by omega
      nlinarith
    have hsq := Nat.mul_self_le_mul_self hh
    unfold weightK
    nlinarith

lemma posE_bound (N p c : ℕ) (hN : 3 ≤ N) (hp : 1 ≤ p) (hpN : p+1 ≤ N)
    (hc : c ≤ min (N-1-p) (p-1)) : posE p c ≤ N.choose 2 := by
  obtain ⟨hb,hg⟩ := (staircase_positions_candidate N hN).1 p c hp hpN hc
  rw [staircase_length] at hb
  omega

end OG.L4
