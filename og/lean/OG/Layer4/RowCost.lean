/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.PotentialBounds
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma sum_fin_Ico {A : Type*} [AddCommMonoid A] (f : ℕ → A) (a b : ℕ) :
    ∑ i : Fin (b-a), f (a+i.val)=∑ j ∈ Finset.Ico a b, f j := by
  apply Finset.sum_bij (fun i _ => a+i.val)
  · intro i hi; have := i.isLt; simp only [Finset.mem_Ico]; omega
  · intro i hi j hj he; apply Fin.ext; omega
  · intro j hj
    have hh := Finset.mem_Ico.mp hj
    exact ⟨⟨j-a,by omega⟩,Finset.mem_univ _,by dsimp only; omega⟩
  · intro i hi; rfl

lemma horizontalCost_start {N : ℕ} (r : GridPair N) (c : ℕ) : horizontalCost r r.k c=0 := by
  unfold horizontalCost
  apply Finset.sum_eq_zero
  intro j hj
  have := (Finset.mem_Ico.mp hj).1
  rw [if_neg (by omega)]

lemma horizontalCost_end {N : ℕ} (r : GridPair N) (c : ℕ) :
    horizontalCost r r.l c=∑ j ∈ Finset.Ico r.k r.l, (weightK N+posE j c) := by
  unfold horizontalCost
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_pos (Finset.mem_Ico.mp hj).2]

lemma rowEdges_cost {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) :
    (∑ e ∈ rowEdges hN r, (weightK N+(e.val+1))) = horizontalCost r r.l (rowLevel r)+
      verticalCost N r.k (rowLevel r) (mu N r.k)+verticalCost N r.l (rowLevel r) (mu N r.l) := by
  rw [sum_rowEdges hN r,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [moveEdge_pos,movePos,pathMove,moveE,moveS,Bool.false_eq_true,↓reduceIte]
  rw [sum_fin_Ico (fun j => weightK N+posE j (rowLevel r)),
    sum_fin_Ico (fun c => weightK N+posS r.k c),sum_fin_Ico (fun c => weightK N+posS r.l c)]
  rw [horizontalCost_end]
  simp only [verticalCost,Nat.add_assoc]

def rowAnchor {N : ℕ} (r : GridPair N) : ℕ := if mu N r.k ≤ mu N r.l then r.l else r.k
def rowUp {N : ℕ} (r : GridPair N) : Bool := decide (mu N r.k ≤ mu N r.l)
def candidatePhi {N : ℕ} (r : GridPair N) (p c : ℕ) : ℤ := gridPhi r (rowLevel r) (rowAnchor r) (rowUp r) p c

lemma rowAnchor_bounds {N : ℕ} (r : GridPair N) : 1 ≤ rowAnchor r ∧ rowAnchor r ≤ N := by
  have := r.hk; have := r.hkl; have := r.hl
  unfold rowAnchor
  split_ifs <;> omega

lemma row_spike_anchor {N : ℕ} (r : GridPair N) (p c : ℕ) (hc : c < mu N p) :
    ((p=r.k ∨ p=r.l) ∧ rowLevel r ≤ c) ↔ rowLevel r ≤ c ∧ p=rowAnchor r := by
  unfold rowLevel rowAnchor
  split_ifs <;> constructor
  all_goals rintro hh
  all_goals rcases hh with ⟨hh1,hh2⟩
  all_goals first | (subst p; omega) | (rcases hh1 with hh1 | hh1 <;> subst p <;> omega)

lemma candidatePhi_difference {N : ℕ} (hN : 3 ≤ N) (r : GridPair N) :
    candidatePhi r r.l (mu N r.l)-candidatePhi r r.k (mu N r.k)=
      (∑ e ∈ rowEdges hN r, (weightK N+(e.val+1)) : ℕ) := by
  rw [rowEdges_cost]
  by_cases h : mu N r.k ≤ mu N r.l
  · have ha : rowLevel r=mu N r.k := min_eq_left h
    simp only [candidatePhi,gridPhi,rowAnchor,rowUp,h,↓reduceIte,decide_true,upSign,ha,
      min_self,min_eq_right h,Nat.sub_self,Nat.sub_eq_zero_of_le h,Int.natCast_zero,
      mul_zero,zero_mul,sub_zero,add_zero,one_mul,horizontalCost_start,pointDistance,
      le_refl,verticalCost_zero N r.k (mu N r.k) (mu N r.k) (le_refl _)]
    push_cast
    ring
  · have h' : mu N r.l ≤ mu N r.k := by omega
    have ha : rowLevel r=mu N r.l := min_eq_right h'
    simp only [candidatePhi,gridPhi,rowAnchor,rowUp,h,↓reduceIte,decide_false,upSign,Bool.false_eq_true,ha,
      min_self,min_eq_right h',Nat.sub_self,Nat.sub_eq_zero_of_le h',Int.natCast_zero,
      mul_zero,zero_mul,sub_zero,add_zero,neg_one_mul,horizontalCost_start,pointDistance,
      le_refl,verticalCost_zero N r.l (mu N r.l) (mu N r.l) (le_refl _)]
    push_cast
    ring

end OG.L4
