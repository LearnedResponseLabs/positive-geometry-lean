/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.LowestDegree
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem minor_union_card (N : ℕ) (j : Fin N) (Y : Finset (Fin N)) (hY : Y⊆cutPairs N j) :
    (absent N j∪Y).card=(pairsIn N j).card+Y.card ∧
    (pairsIn N j∪Y).card=(pairsIn N j).card+Y.card := by
  have hPY := (pairs_cut_disjoint N j).mono_right hY
  have hZY : Disjoint (absent N j) Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hh := (Finset.mem_sdiff.mp hx).2
    exact hh (Finset.mem_union_right _ (hY hy))
  rw [Finset.card_union_of_disjoint hPY,Finset.card_union_of_disjoint hZY,(cut_pairs_count N j).2]
  exact ⟨rfl,rfl⟩

theorem lowest_part (N : ℕ) (hN : 2≤N) (j : Fin N) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧
      homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)=
        C ε*2^(pairsIn N j).card*minorRC (genericSkew N) (absent N j) (pairsIn N j) := by
  classical
  obtain ⟨ε,hε,η,hη,hexp⟩ := core_minor_expansion_b N hN j
  have hhom (Y : Finset (Fin N)) (hY : Y⊆cutPairs N j) :
      (minorRC (genericSkew N) (absent N j∪Y) (pairsIn N j∪Y)).IsHomogeneous ((pairsIn N j).card+Y.card) := by
    have hc := minor_union_card N j Y hY
    rw [← hc.1]
    exact minor_homogeneous N _ _ (hc.1.trans hc.2.symm)
  have hhc (Y : Finset (Fin N)) (hY : Y⊆cutPairs N j) :
      homogeneousComponent (pairsIn N j).card
        (C (η Y)*minorRC (genericSkew N) (absent N j∪Y) (pairsIn N j∪Y)) =
      if Y=∅ then C (η ∅)*minorRC (genericSkew N) (absent N j) (pairsIn N j) else 0 := by
    rw [homogeneousComponent_C_mul,homogeneousComponent_of_mem (hhom Y hY)]
    by_cases hy : Y=∅
    · subst Y; simp
    · have hcard : 0<Y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hy)
      have hn : (pairsIn N j).card≠(pairsIn N j).card+Y.card := by omega
      simp [hy,hn]
  have hscale : (C ε : MvPolynomial (SkewVar N) ℤ)*2^(pairsIn N j).card=C (ε*2^(pairsIn N j).card) := by simp
  refine ⟨ε*η ∅,?_,?_⟩
  · rcases hε with hε|hε <;> rcases hη ∅ with hη|hη <;> simp [hε,hη]
  · rw [hexp,hscale,homogeneousComponent_C_mul,map_sum]
    have hsum : (∑ Y∈(cutPairs N j).powerset,
        homogeneousComponent (pairsIn N j).card
          (C (η Y)*minorRC (genericSkew N) (absent N j∪Y) (pairsIn N j∪Y))) =
        C (η ∅)*minorRC (genericSkew N) (absent N j) (pairsIn N j) := by
      calc
        _ = ∑ Y∈(cutPairs N j).powerset,if Y=∅ then C (η ∅)*minorRC (genericSkew N) (absent N j) (pairsIn N j) else 0 := by
          apply Finset.sum_congr rfl
          intro Y hY
          exact hhc Y (Finset.mem_powerset.mp hY)
        _ = _ := by simp
    rw [hsum]
    simp only [map_mul,map_pow,map_ofNat]
    ring

theorem support_C_mul_int {N : ℕ} (a : ℤ) (ha : a≠0) (f : MvPolynomial (SkewVar N) ℤ) :
    (C a*f).support=f.support := by
  classical
  ext b
  simp only [mem_support_iff,coeff_C_mul,mul_ne_zero_iff]
  exact ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩

theorem lowest_support (N : ℕ) (hN : 2≤N) (j : Fin N) :
    (homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support =
      (minorRC (genericSkew N) (absent N j) (pairsIn N j)).support := by
  obtain ⟨ε,hε,he⟩ := lowest_part N hN j
  rw [he,show C ε*2^(pairsIn N j).card=C (ε*2^(pairsIn N j).card) by simp]
  apply support_C_mul_int
  have hε0 : ε≠0 := by rcases hε with hε|hε <;> simp [hε]
  exact mul_ne_zero hε0 (pow_ne_zero _ (by norm_num))

end OG.Layer3
