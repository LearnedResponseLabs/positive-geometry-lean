/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.MatchingSupport
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

def defectSum {N : ℕ} (j : Fin N) (b : SkewVar N →₀ ℕ) : ℤ := ∑ e : SkewVar N,(b e : ℤ)*edgeDefect j e

theorem defectSum_nonneg {N : ℕ} (j : Fin N) (b : SkewVar N →₀ ℕ) : 0≤defectSum j b := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem weight_potential (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hc : ∀ e,b e≠0 → CrossEdge j e) :
    weight b+defectSum j b=∑ x : Fin N,(vdeg b x : ℤ)*vertexPotential j x := by
  rw [potential_handshake]
  unfold weight defectSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hb : b e=0
  · simp [hb]
  · rw [← mul_add,edge_weight_defect N j e (hc e hb)]

theorem defectSum_matching (N : ℕ) (j : Fin N) : defectSum j (edgeIndicator (sumClass N j))=0 := by
  classical
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e∈sumClass N j
  · have hd := (edge_defect_zero_iff N j e (class_crosses j e he)).mpr he
    rw [hd,mul_zero]
  · simp [edgeIndicator,he]

theorem minor_weight_defect (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(minorRC (genericSkew N) (absent N j) (pairsIn N j)).support) :
    weight b+defectSum j b=weight (edgeIndicator (sumClass N j)) := by
  have hmatch := matching_minor_support N j
  have hprofile := (minor_degrees N (absent N j) (pairsIn N j) (cut_pairs_count N j).2).1
  have hpot : (∑ x : Fin N,(vdeg b x : ℤ)*vertexPotential j x)=
      ∑ x : Fin N,(vdeg (edgeIndicator (sumClass N j)) x : ℤ)*vertexPotential j x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hprofile b hb x,hprofile _ hmatch x]
  rw [weight_potential N j b (minor_cross N j b hb),hpot,← weight_potential N j _ (minor_cross N j _ hmatch),defectSum_matching,add_zero]

theorem minor_zero_defect (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(minorRC (genericSkew N) (absent N j) (pairsIn N j)).support)
    (hd : defectSum j b=0) : b=edgeIndicator (sumClass N j) := by
  apply class_support_unique N j b hb
  intro e hbe
  apply (edge_defect_zero_iff N j e (minor_cross N j b hb e hbe)).mp
  have hterm : (b e : ℤ)*edgeDefect j e≤defectSum j b :=
    Finset.single_le_sum (f:=fun f : SkewVar N => (b f : ℤ)*edgeDefect j f) (fun f _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ e)
  have hnon : 0≤(b e : ℤ)*edgeDefect j e := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [hd] at hterm
  have hmul : (b e : ℤ)*edgeDefect j e=0 := le_antisymm hterm hnon
  have hcast : (b e : ℤ)≠0 := by exact_mod_cast hbe
  exact (mul_eq_zero.mp hmul).resolve_left hcast

theorem minor_strict_weight (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(minorRC (genericSkew N) (absent N j) (pairsIn N j)).support)
    (hne : b≠edgeIndicator (sumClass N j)) : weight b<weight (edgeIndicator (sumClass N j)) := by
  have heq := minor_weight_defect N j b hb
  have hn := defectSum_nonneg j b
  have hd : defectSum j b≠0 := fun hd => hne (minor_zero_defect N j b hb hd)
  omega

theorem core_newton_lowest_b (N : ℕ) (hN : 2 ≤ N) (j : Fin N) :
    (∀ b ∈ (facet (genericSkew N) j).support, (pairsIn N j).card ≤ totalDeg b) ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j) =
        C ε * 2 ^ (pairsIn N j).card * minorRC (genericSkew N) (absent N j) (pairsIn N j)) ∧
    (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support.card =
      (pairsIn N j).card.factorial ∧
    edgeIndicator (sumClass N j) ∈
      (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support ∧
    ∀ b ∈ (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support,
      b ≠ edgeIndicator (sumClass N j) → weight b < weight (edgeIndicator (sumClass N j)) := by
  refine ⟨facet_degree_lower N hN j,lowest_part N hN j,?_,?_,?_⟩
  · rw [lowest_support N hN j]
    have hh := ((minor_degrees N (absent N j) (pairsIn N j) (cut_pairs_count N j).2).2 (absent_pairs_disjoint N j)).1
    rw [(cut_pairs_count N j).2] at hh
    exact hh
  · rw [lowest_support N hN j]
    exact matching_minor_support N j
  · intro b hb hne
    rw [lowest_support N hN j] at hb
    exact minor_strict_weight N j b hb hne

end OG.Layer3
