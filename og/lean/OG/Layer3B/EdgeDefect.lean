/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.LowestDegree
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open BigOperators MvPolynomial
namespace OG.Layer3

def cyclicLabel {N : ℕ} (j : Fin N) (x : Fin N) : ℤ :=
  if 2*x.val+1<j.val then (x.val : ℤ)+N else x.val

def edgeDefect {N : ℕ} (j : Fin N) (e : SkewVar N) : ℤ :=
  (cyclicLabel j e.val.1+cyclicLabel j e.val.2-((j.val:ℤ)+N-1))^2

def vertexPotential {N : ℕ} (j : Fin N) (x : Fin N) : ℤ :=
  if x∈pairsIn N j then
    2*(cyclicLabel j x)^2+((N:ℤ)-2*((j.val:ℤ)+N-1))*cyclicLabel j x
  else 2*(cyclicLabel j x)^2-((N:ℤ)+2*((j.val:ℤ)+N-1))*cyclicLabel j x+((j.val:ℤ)+N-1)^2

theorem edgeWeight_sorted {N : ℕ} (e : SkewVar N) :
    edgeWeight e=((e.val.2.val:ℤ)-e.val.1.val)^2-N*((e.val.2.val:ℤ)-e.val.1.val) := by
  have hlt : e.val.1.val<e.val.2.val := e.property
  have hN := e.val.2.isLt
  have hmod : ((e.val.1.val:ℤ)-e.val.2.val) % (N:ℤ) = (N:ℤ)+e.val.1.val-e.val.2.val := by
    rw [show (e.val.1.val:ℤ)-e.val.2.val=((N:ℤ)+e.val.1.val-e.val.2.val)-N by ring,Int.sub_emod_right]
    apply Int.emod_eq_of_lt <;> omega
  simp only [edgeWeight,weightW,hmod]
  ring

theorem edge_weight_defect (N : ℕ) (j : Fin N) (e : SkewVar N)
    (hc : (e.val.1∈pairsIn N j ∧ e.val.2∈absent N j) ∨ (e.val.2∈pairsIn N j ∧ e.val.1∈absent N j)) :
    edgeWeight e+edgeDefect j e=vertexPotential j e.val.1+vertexPotential j e.val.2 := by
  rw [edgeWeight_sorted]
  have hlt : e.val.1.val<e.val.2.val := e.property
  rcases hc with hc|hc
  · have hpa := (mem_pairs j e.val.1).mp hc.1
    have hzb := (mem_absent j e.val.2).mp hc.2
    have ha : ¬2*e.val.1.val+1<j.val := by omega
    have hb : ¬2*e.val.2.val+1<j.val := by omega
    have hnp : e.val.2∉pairsIn N j := by intro hp;have := (mem_pairs j e.val.2).mp hp;omega
    simp only [edgeDefect,vertexPotential,if_pos hc.1,if_neg hnp,cyclicLabel,if_neg ha,if_neg hb]
    ring
  · have hpb := (mem_pairs j e.val.2).mp hc.1
    have hza := (mem_absent j e.val.1).mp hc.2
    have ha : 2*e.val.1.val+1<j.val := by omega
    have hb : ¬2*e.val.2.val+1<j.val := by omega
    have hnp : e.val.1∉pairsIn N j := by intro hp;have := (mem_pairs j e.val.1).mp hp;omega
    simp only [edgeDefect,vertexPotential,if_pos hc.1,if_neg hnp,cyclicLabel,if_pos ha,if_neg hb]
    ring

theorem edge_defect_zero_iff (N : ℕ) (j : Fin N) (e : SkewVar N)
    (hc : (e.val.1∈pairsIn N j ∧ e.val.2∈absent N j) ∨ (e.val.2∈pairsIn N j ∧ e.val.1∈absent N j)) :
    edgeDefect j e=0 ↔ e∈sumClass N j := by
  have hlt : e.val.1.val<e.val.2.val := e.property
  simp only [edgeDefect,sq_eq_zero_iff,sumClass,Finset.mem_filter,Finset.mem_univ,true_and,sum_mod_iff]
  rcases hc with hc|hc
  · have hpa := (mem_pairs j e.val.1).mp hc.1
    have hzb := (mem_absent j e.val.2).mp hc.2
    have ha : ¬2*e.val.1.val+1<j.val := by omega
    have hb : ¬2*e.val.2.val+1<j.val := by omega
    simp only [cyclicLabel,if_neg ha,if_neg hb]
    omega
  · have hpb := (mem_pairs j e.val.2).mp hc.1
    have hza := (mem_absent j e.val.1).mp hc.2
    have ha : 2*e.val.1.val+1<j.val := by omega
    have hb : ¬2*e.val.2.val+1<j.val := by omega
    simp only [cyclicLabel,if_pos ha,if_neg hb]
    omega

end OG.Layer3
