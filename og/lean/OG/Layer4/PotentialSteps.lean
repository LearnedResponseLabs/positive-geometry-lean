/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.CostSums
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace OG.L4

def pointDistance (p q : ℕ) : ℕ := if p ≤ q then q-p else p-q

def upSign (up : Bool) : ℤ := if up then 1 else -1

def gridPhi {N : ℕ} (r : GridPair N) (a anchor : ℕ) (up : Bool) (p c : ℕ) : ℤ :=
  (horizontalCost r p (min c a) : ℤ)+upSign up*((weightK N*a : ℕ)+
    (verticalCost N p a c : ℤ)-(pointDistance p anchor : ℤ)*((c-a : ℕ) : ℤ))-
    ((a-c : ℕ) : ℤ)*(p : ℤ)

lemma verticalCost_zero (N p a c : ℕ) (h : c ≤ a) : verticalCost N p a c=0 := by
  simp [verticalCost,Finset.Ico_eq_empty_of_le h]

lemma pointDistance_step_down (p q : ℕ) (h : p < q) : pointDistance p q=pointDistance (p+1) q+1 := by
  unfold pointDistance
  split_ifs <;> omega

lemma pointDistance_step_up (p q : ℕ) (h : q ≤ p) : pointDistance (p+1) q=pointDistance p q+1 := by
  unfold pointDistance
  split_ifs <;> omega

lemma pointDistance_bounds (N p q : ℕ) (hp : p ≤ N) (hq : q ≤ N) :
    pointDistance p q ≤ N ∧ (pointDistance p q=0 ↔ p=q) := by
  unfold pointDistance
  split_ifs <;> omega

lemma gridPhi_horizontal_below {N : ℕ} (r : GridPair N) (a anchor p c : ℕ) (up : Bool) (hc : c < a) :
    gridPhi r a anchor up (p+1) c-gridPhi r a anchor up p c =
      (if r.k ≤ p ∧ p < r.l then (weightK N+posE p c : ℕ) else 0)-((a-c : ℕ) : ℤ) := by
  unfold gridPhi
  rw [min_eq_left (by omega),horizontalCost_step_p,verticalCost_zero N (p+1) a c (by omega),verticalCost_zero N p a c (by omega)]
  simp only [Nat.sub_eq_zero_of_le (by omega : c ≤ a),Int.natCast_zero,mul_zero,sub_zero,add_zero,
    Int.natCast_add,Int.natCast_one]
  split_ifs <;> push_cast <;> ring

lemma gridPhi_vertical_below {N : ℕ} (r : GridPair N) (a anchor p c : ℕ) (up : Bool) (hc : c < a) :
    gridPhi r a anchor up p (c+1)-gridPhi r a anchor up p c = (horizontalRise r p c+p : ℕ) := by
  unfold gridPhi
  rw [min_eq_left (by omega),min_eq_left (by omega),horizontalCost_step_c,
    verticalCost_zero N p a (c+1) (by omega),verticalCost_zero N p a c (by omega)]
  have hs : a-c=a-(c+1)+1 := by omega
  rw [hs]
  simp only [Nat.sub_eq_zero_of_le (by omega : c ≤ a),Nat.sub_eq_zero_of_le (by omega : c+1 ≤ a),
    Int.natCast_zero,mul_zero,sub_zero,add_zero,Int.natCast_add,Int.natCast_one]
  ring

lemma gridPhi_vertical_above {N : ℕ} (r : GridPair N) (a anchor p c : ℕ) (up : Bool) (hc : a ≤ c) :
    gridPhi r a anchor up p (c+1)-gridPhi r a anchor up p c =
      upSign up*((weightK N+posS p c : ℕ)-(pointDistance p anchor : ℤ)) := by
  unfold gridPhi
  rw [min_eq_right (by omega),min_eq_right hc,verticalCost_step_c N p a c hc]
  have hs : c+1-a=(c-a)+1 := by omega
  rw [hs]
  simp only [Nat.sub_eq_zero_of_le hc,Nat.sub_eq_zero_of_le (by omega : a ≤ c+1),
    Int.natCast_zero,zero_mul,sub_zero,Int.natCast_add,Int.natCast_one]
  ring

lemma gridPhi_horizontal_above {N : ℕ} (r : GridPair N) (a anchor p c : ℕ) (up : Bool) (hc : a ≤ c) :
    gridPhi r a anchor up (p+1) c-gridPhi r a anchor up p c =
      (if r.k ≤ p ∧ p < r.l then (weightK N+posE p a : ℕ) else 0)+
        upSign up*((verticalRise p a c : ℤ)+(if p < anchor then ((c-a : ℕ) : ℤ) else -((c-a : ℕ) : ℤ))) := by
  unfold gridPhi
  rw [min_eq_right hc,horizontalCost_step_p,verticalCost_step_p]
  simp only [Nat.sub_eq_zero_of_le hc,Int.natCast_zero,zero_mul,sub_zero,Int.natCast_add]
  by_cases hp : p < anchor
  · rw [if_pos hp,pointDistance_step_down p anchor hp]
    push_cast
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hp,pointDistance_step_up p anchor (by omega)]
    push_cast
    split_ifs <;> push_cast <;> ring

end OG.L4
