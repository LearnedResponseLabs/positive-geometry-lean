/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.CutExpansion
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

noncomputable def cutPreimage (N : ℕ) (j : Fin N) (Y : Finset (Fin N)) : Finset (Fin N) :=
  (cutColumns N j).filter fun c => (facetSel N j c).1∈Y

theorem cut_image_preimage (N : ℕ) (j : Fin N) (Y : Finset (Fin N)) (hY : Y⊆cutPairs N j) :
    (cutPreimage N j Y).image (fun c => (facetSel N j c).1)=Y := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hc).2
  · intro hx
    obtain ⟨c,hc⟩ := selected_cut_surjective N j x (hY hx)
    apply Finset.mem_image.mpr
    refine ⟨c,?_,hc⟩
    simp only [cutPreimage,cutColumns,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hc.symm ▸ hY hx,hc.symm ▸ hx⟩

theorem cut_preimage_image (N : ℕ) (j : Fin N) (Z : Finset (Fin N)) (hZ : Z⊆cutColumns N j) :
    cutPreimage N j (Z.image (fun c => (facetSel N j c).1))=Z := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨b,hb,hbc⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
    have hbcut := (Finset.mem_filter.mp (hZ hb)).2
    have he := selected_cut_injective N j b c hbcut hbc
    simpa [← he] using hb
  · intro hc
    exact Finset.mem_filter.mpr ⟨hZ hc,Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩

theorem cut_powerset_reindex (N : ℕ) (j : Fin N)
    (f : Finset (Fin N) → MvPolynomial (SkewVar N) ℤ) :
    (∑ Z∈(cutColumns N j).powerset,f (Z.image (fun c => (facetSel N j c).1))) =
      ∑ Y∈(cutPairs N j).powerset,f Y := by
  classical
  apply Finset.sum_bij (fun Z _ => Z.image (fun c => (facetSel N j c).1))
  · intro Z hZ
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ((Finset.mem_powerset.mp hZ) hc)).2
  · intro Z hZ W hW he
    have h1 := cut_preimage_image N j Z (Finset.mem_powerset.mp hZ)
    have h2 := cut_preimage_image N j W (Finset.mem_powerset.mp hW)
    rw [he] at h1
    exact h1.symm.trans h2
  · intro Y hY
    refine ⟨cutPreimage N j Y,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    exact cut_image_preimage N j Y (Finset.mem_powerset.mp hY)
  · intro Z hZ
    rfl

theorem core_minor_expansion_b (N : ℕ) (hN : 2 ≤ N) (j : Fin N) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ η : Finset (Fin N) → ℤ, (∀ Y, η Y = 1 ∨ η Y = -1) ∧
      facet (genericSkew N) j = C ε * 2 ^ (pairsIn N j).card *
        ∑ Y ∈ (cutPairs N j).powerset,
          C (η Y) * minorRC (genericSkew N) (absent N j ∪ Y) (pairsIn N j ∪ Y) := by
  classical
  have hterm (Y : Finset (Fin N)) : ∃ η : ℤ, (η=1 ∨ η = -1) ∧
      (Y⊆cutPairs N j → (mixColumns (cutPreimage N j Y) (cutSkew N j) (normalTerminal j ∅)).det =
        C η * minorRC (genericSkew N) (absent N j ∪ Y) (pairsIn N j ∪ Y)) := by
    by_cases hY : Y⊆cutPairs N j
    · obtain ⟨η,hη,he⟩ := cut_term_minor N j (cutPreimage N j Y) (Finset.filter_subset _ _)
      rw [cut_image_preimage N j Y hY] at he
      exact ⟨η,hη,fun _ => he⟩
    · exact ⟨1,Or.inl rfl,fun hh => False.elim (hY hh)⟩
  choose η hη he using hterm
  have hsum : (∑ Z∈(cutColumns N j).powerset,(mixColumns Z (cutSkew N j) (normalTerminal j ∅)).det) =
      ∑ Y∈(cutPairs N j).powerset,C (η Y)*minorRC (genericSkew N) (absent N j∪Y) (pairsIn N j∪Y) := by
    calc
      _ = ∑ Z∈(cutColumns N j).powerset,C (η (Z.image (fun c => (facetSel N j c).1)))*
          minorRC (genericSkew N) (absent N j∪Z.image (fun c => (facetSel N j c).1))
            (pairsIn N j∪Z.image (fun c => (facetSel N j c).1)) := by
        apply Finset.sum_congr rfl
        intro Z hZ
        have hz := Finset.mem_powerset.mp hZ
        have hy : Z.image (fun c => (facetSel N j c).1)⊆cutPairs N j := by
          intro x hx
          obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp (hz hc)).2
        have hh := he _ hy
        rw [cut_preimage_image N j Z hz] at hh
        exact hh
      _ = _ := cut_powerset_reindex N j (fun Y => C (η Y)*minorRC (genericSkew N) (absent N j∪Y) (pairsIn N j∪Y))
  have hfull (x : Fin N) (hx : x∈pairsIn N j) :
      (∃ u,facetSel N j u=(x,0)) ∧ ∃ v,facetSel N j v=(x,1) := by
    have hp := (mem_pairs j x).mp hx
    constructor
    · apply (facetSel_occ N j (x,0)).mpr
      simp only [Fin.val_zero]; omega
    · apply (facetSel_occ N j (x,1)).mpr
      simp only [Fin.val_one]; omega
  have hsgn : ((-1 : ℤ)^(pairsIn N j).card)=1 ∨ ((-1 : ℤ)^(pairsIn N j).card) = -1 :=
    Int.isUnit_iff.mp ((show IsUnit (-1 : ℤ) by norm_num).pow _)
  refine ⟨(-1)^(pairsIn N j).card,hsgn,η,hη,?_⟩
  rw [facet_as_selection,processed_factor (facetSel N j) (facetSel_injective N j) (pairsIn N j) hfull,
    processed_expansion,hsum]
  have hfac : (-2 : MvPolynomial (SkewVar N) ℤ)^(pairsIn N j).card =
      C ((-1 : ℤ)^(pairsIn N j).card)*2^(pairsIn N j).card := by
    rw [map_pow,← mul_pow]
    congr 1
    norm_num
  rw [hfac]

end OG.Layer3
