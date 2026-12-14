/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.IntervalTerminal
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem selected_label_mem (N : ℕ) (j : Fin N) (c : Fin N) :
    (facetSel N j c).1∈pairsIn N j ∪ cutPairs N j := by
  have hh := (facetSel_occ N j (facetSel N j c)).mp ⟨c,rfl⟩
  have hfin := (facetSel N j c).2.isLt
  simp only [Finset.mem_union,mem_pairs,cutPairs,(core_cut_pairs_location N j _).1,(core_cut_pairs_location N j _).2]
  omega

theorem selected_cut_injective (N : ℕ) (j : Fin N) (a b : Fin N)
    (ha : (facetSel N j a).1∈cutPairs N j)
    (he : (facetSel N j a).1=(facetSel N j b).1) : a=b := by
  apply facetSel_injective N j
  apply Prod.ext he
  apply Fin.ext
  have h1 := (facetSel_occ N j (facetSel N j a)).mp ⟨a,rfl⟩
  have h2 := (facetSel_occ N j (facetSel N j b)).mp ⟨b,rfl⟩
  have hfa := (facetSel N j a).2.isLt
  have hfb := (facetSel N j b).2.isLt
  have hv := congrArg Fin.val he
  simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j _).1,(core_cut_pairs_location N j _).2] at ha
  omega

theorem selected_cut_surjective (N : ℕ) (j : Fin N) (x : Fin N) (hx : x∈cutPairs N j) :
    ∃ c, (facetSel N j c).1=x := by
  simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,(core_cut_pairs_location N j x).2] at hx
  rcases hx with hx|hx
  · obtain ⟨c,hc⟩ := (facetSel_occ N j (x,0)).mpr (by simp only [Fin.val_zero]; omega)
    exact ⟨c,congrArg Prod.fst hc⟩
  · obtain ⟨c,hc⟩ := (facetSel_occ N j (x,1)).mpr (by simp only [Fin.val_one]; omega)
    exact ⟨c,congrArg Prod.fst hc⟩

noncomputable def cutColumns (N : ℕ) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun c => (facetSel N j c).1∈cutPairs N j

noncomputable def cutSkew (N : ℕ) (j : Fin N) : Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ) :=
  fun r c => if (facetSel N j c).2.val=0 then genericSkew N r (facetSel N j c).1
    else -genericSkew N r (facetSel N j c).1

theorem processed_expansion (N : ℕ) (j : Fin N) :
    (processedMatrix (facetSel N j) (pairsIn N j)).det =
      ∑ Z∈(cutColumns N j).powerset, (mixColumns Z (cutSkew N j) (normalTerminal j ∅)).det := by
  classical
  apply column_subset_expansion
  intro r c
  have hlt := (facetSel N j c).2.isLt
  by_cases ht : (facetSel N j c).1∈cutPairs N j
  · have hp : (facetSel N j c).1∉pairsIn N j := fun hp => Finset.disjoint_left.mp (pairs_cut_disjoint N j) hp ht
    simp only [cutColumns,Finset.mem_filter,Finset.mem_univ,true_and,ht,if_true,
      processedMatrix,hp,if_false,normalTerminal,terminalMode,Finset.notMem_empty,or_false,false_and,
      lift,unitColumn,cutSkew]
    split_ifs <;> ring
  · have hp : (facetSel N j c).1∈pairsIn N j := (Finset.mem_union.mp (selected_label_mem N j c)).resolve_right ht
    simp only [cutColumns,Finset.mem_filter,Finset.mem_univ,true_and,ht,if_false,
      processedMatrix,hp,if_true,normalTerminal,terminalMode,Finset.notMem_empty,or_false,true_and]
    by_cases h0 : (facetSel N j c).2.val=0
    · have h1 : (facetSel N j c).2.val≠1 := by omega
      simp [h0,h1]
    · have h1 : (facetSel N j c).2.val=1 := by omega
      simp [h0,h1]

theorem cut_term_minor (N : ℕ) (j : Fin N) (Z : Finset (Fin N)) (hZ : Z ⊆ cutColumns N j) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧
      (mixColumns Z (cutSkew N j) (normalTerminal j ∅)).det =
        C ε * minorRC (genericSkew N) (absent N j ∪ Z.image (fun c => (facetSel N j c).1))
          (pairsIn N j ∪ Z.image (fun c => (facetSel N j c).1)) := by
  classical
  let Y := Z.image (fun c => (facetSel N j c).1)
  have hY : Y ⊆ cutPairs N j := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hZ hc)).2
  have hmem (c : Fin N) : (facetSel N j c).1∈Y ↔ c∈Z := by
    constructor
    · intro hc
      obtain ⟨b,hb,hbc⟩ := Finset.mem_image.mp hc
      have hbcut := (Finset.mem_filter.mp (hZ hb)).2
      have he := selected_cut_injective N j b c hbcut hbc
      simpa [← he] using hb
    · intro hc
      exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
  let sg : Fin N → ℤ := fun c => if c∈Z ∧ (facetSel N j c).2.val=1 then -1 else 1
  have hsunit (c : Fin N) : IsUnit (sg c) := by dsimp [sg]; split_ifs <;> norm_num
  have hs : (∏ c,sg c)=1 ∨ (∏ c,sg c) = -1 := Int.isUnit_iff.mp (IsUnit.prod_iff.mpr (fun c _ => hsunit c))
  have heq : mixColumns Z (cutSkew N j) (normalTerminal j ∅) =
      fun r c => (C (sg c)) * normalTerminal j Y r c := by
    ext r c
    by_cases hc : c∈Z
    · have ht := (Finset.mem_filter.mp (hZ hc)).2
      have hp : (facetSel N j c).1∉pairsIn N j := fun hp => Finset.disjoint_left.mp (pairs_cut_disjoint N j) hp ht
      have hm : (facetSel N j c).1∈Y := (hmem c).mpr hc
      have hlt := (facetSel N j c).2.isLt
      simp only [mixColumns,hc,if_true,normalTerminal,terminalMode,hm,or_true,sg,true_and,cutSkew]
      by_cases h0 : (facetSel N j c).2.val=0
      · have h1 : (facetSel N j c).2.val≠1 := by omega
        simp [h0,h1]
      · have h1 : (facetSel N j c).2.val=1 := by omega
        simp [h0,h1]
    · have hm : (facetSel N j c).1∉Y := fun hm => hc ((hmem c).mp hm)
      simp [mixColumns,hc,normalTerminal,terminalMode,hm,sg]
  obtain ⟨ε,hε,hdet⟩ := normalTerminal_minor N j Y hY
  refine ⟨(∏ c,sg c)*ε,?_,?_⟩
  · rcases hs with hs|hs <;> rcases hε with hε|hε <;> simp [hs,hε]
  · rw [heq]
    have hd := Matrix.det_mul_row (fun c => (C (sg c) : MvPolynomial (SkewVar N) ℤ)) (normalTerminal j Y)
    calc
      _ = (∏ c,C (sg c)) * (normalTerminal j Y).det := hd
      _ = _ := by rw [hdet,← map_prod,map_mul]; ring

end OG.Layer3
