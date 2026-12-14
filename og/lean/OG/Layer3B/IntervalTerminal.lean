/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.TerminalColumns
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem interval_card (N : ℕ) (j : Fin N) : (cycInterval N j.val N).card=N := by
  classical
  calc
    _ = (Finset.range N).card := by
      apply Finset.card_bij (fun x _ => x.val-j.val)
      · intro x hx
        have hh := (mem_interval j x).mp hx
        simp only [Finset.mem_range]
        omega
      · intro x hx y hy he
        have h1 := (mem_interval j x).mp hx
        have h2 := (mem_interval j y).mp hy
        apply Fin.ext; omega
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        refine ⟨⟨j.val+b,by omega⟩,?_,by simp⟩
        rw [mem_interval]; dsimp; omega
    _ = N := Finset.card_range N

noncomputable def facetSel (N : ℕ) (j : Fin N) : Fin N → Col N :=
  fun c => (colEquiv N).symm ((cycInterval N j.val N).orderEmbOfFin (interval_card N j) c)

theorem facetSel_injective (N : ℕ) (j : Fin N) : Function.Injective (facetSel N j) :=
  (colEquiv N).symm.injective.comp ((cycInterval N j.val N).orderEmbOfFin (interval_card N j)).injective

theorem facetSel_occ (N : ℕ) (j : Fin N) (q : Col N) :
    (∃ c, facetSel N j c=q) ↔ j.val ≤ 2*q.1.val+q.2.val ∧ 2*q.1.val+q.2.val < j.val+N := by
  have he : colEquiv N q=(⟨2*q.1.val+q.2.val,by have := q.2.isLt; omega⟩ : Fin (2*N)) := by
    apply Fin.ext
    simp [colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [show (∃ c,facetSel N j c=q) ↔ colEquiv N q∈cycInterval N j.val N from
    selection_mem _ (interval_card N j) q,he,mem_interval]

theorem facet_as_selection (N : ℕ) (j : Fin N) :
    facet (genericSkew N) j=(selectionMatrix (facetSel N j)).det := by
  simp only [facet,plucker,dif_pos (interval_card N j)]
  rfl

theorem pairs_cut_disjoint (N : ℕ) (j : Fin N) : Disjoint (pairsIn N j) (cutPairs N j) := by
  rw [Finset.disjoint_left]
  intro x hp ht
  have hh := (mem_pairs j x).mp hp
  simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,(core_cut_pairs_location N j x).2] at ht
  omega

noncomputable def terminalMode {N : ℕ} (j : Fin N) (Y : Finset (Fin N)) (c : Fin N) : Prop :=
  ((facetSel N j c).1∈pairsIn N j ∧ (facetSel N j c).2.val=1) ∨ (facetSel N j c).1∈Y

noncomputable def normalTerminal {N : ℕ} (j : Fin N) (Y : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ) := by
  classical
  exact fun r c => if terminalMode j Y c then genericSkew N r (facetSel N j c).1 else unitColumn (facetSel N j c).1 r

theorem normalTerminal_minor (N : ℕ) (j : Fin N) (Y : Finset (Fin N)) (hY : Y ⊆ cutPairs N j) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧
      (normalTerminal j Y).det=C ε*minorRC (genericSkew N) (absent N j ∪ Y) (pairsIn N j ∪ Y) := by
  classical
  let P := pairsIn N j
  let T := cutPairs N j
  let Z := absent N j
  let U := P ∪ (T \ Y)
  have hPT : Disjoint P T := pairs_cut_disjoint N j
  have hPY : Disjoint P Y := hPT.mono_right hY
  have hZY : Disjoint Z Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hz : x∉P ∧ x∉T := by simpa only [Z,absent,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,not_or] using hx
    exact hz.2 (hY hy)
  have hc : (P∪Y).card=(Z∪Y).card := by
    rw [Finset.card_union_of_disjoint hPY,Finset.card_union_of_disjoint hZY]
    rw [(core_cut_pairs_count N j).2]
  have hd : Disjoint (Z∪Y) U := by
    rw [Finset.disjoint_left]
    intro x hx hu
    simp only [U,Z,absent,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and] at hx hu
    have hpyn : x∈P → x∉Y := fun hp hy => Finset.disjoint_left.mp hPY hp hy
    aesop
  have hcover : (Z∪Y)∪U=Finset.univ := by
    ext x
    simp only [U,Z,absent,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,iff_true]
    by_cases hy : x∈Y
    · exact Or.inl (Or.inr hy)
    · by_cases hp : x∈P
      · exact Or.inr (Or.inl hp)
      · by_cases ht : x∈T
        · exact Or.inr (Or.inr ⟨ht,hy⟩)
        · exact Or.inl (Or.inl (by simpa only [Finset.mem_union,not_or] using And.intro hp ht))
  have hselected (c : Fin N) := (facetSel_occ N j (facetSel N j c)).mp ⟨c,rfl⟩
  have hlabel (c : Fin N) : (facetSel N j c).1∈P ∪ T := by
    have hh := hselected c
    have hfin := (facetSel N j c).2.isLt
    simp only [P,T,Finset.mem_union,mem_pairs,cutPairs,(core_cut_pairs_location N j _).1,(core_cut_pairs_location N j _).2]
    omega
  have hnonpair (a b : Fin N) (hpa : (facetSel N j a).1∉P)
      (he : (facetSel N j a).1=(facetSel N j b).1) : a=b := by
    apply facetSel_injective N j
    apply Prod.ext he
    apply Fin.ext
    have h1 := hselected a
    have h2 := hselected b
    have ha := (facetSel N j a).2.isLt
    have hb := (facetSel N j b).2.isLt
    have hn : ¬(j.val≤2*(facetSel N j a).1.val ∧ 2*(facetSel N j a).1.val+1<j.val+N) := by simpa only [P,mem_pairs] using hpa
    have hv := congrArg Fin.val he
    omega
  have hmodeinj (a b : Fin N) (ha : terminalMode j Y a) (hb : terminalMode j Y b)
      (he : (facetSel N j a).1=(facetSel N j b).1) : a=b := by
    by_cases hp : (facetSel N j a).1∈P
    · have hny : (facetSel N j a).1∉Y := fun hy => Finset.disjoint_left.mp hPY hp hy
      have hnyb : (facetSel N j b).1∉Y := he ▸ hny
      have ha1 : (facetSel N j a).2.val=1 := (ha.resolve_right hny).2
      have hb1 : (facetSel N j b).2.val=1 := (hb.resolve_right hnyb).2
      apply facetSel_injective N j
      exact Prod.ext he (Fin.ext (ha1.trans hb1.symm))
    · exact hnonpair a b hp he
  have hunitinj (a b : Fin N) (ha : ¬terminalMode j Y a) (hb : ¬terminalMode j Y b)
      (he : (facetSel N j a).1=(facetSel N j b).1) : a=b := by
    by_cases hp : (facetSel N j a).1∈P
    · have hpb : (facetSel N j b).1∈P := he ▸ hp
      have ha1 : (facetSel N j a).2.val≠1 := fun h => ha (Or.inl ⟨hp,h⟩)
      have hb1 : (facetSel N j b).2.val≠1 := fun h => hb (Or.inl ⟨hpb,h⟩)
      have hfa := (facetSel N j a).2.isLt
      have hfb := (facetSel N j b).2.isLt
      apply facetSel_injective N j
      exact Prod.ext he (Fin.ext (by omega))
    · exact hnonpair a b hp he
  have hcutocc (x : Fin N) (hx : x∈T) : ∃ c, (facetSel N j c).1=x := by
    have ht : 2*x.val=j.val+N-1 ∨ 2*x.val+1=j.val := by
      simpa only [T,cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,(core_cut_pairs_location N j x).2] using hx
    rcases ht with ht|ht
    · obtain ⟨c,hc⟩ := (facetSel_occ N j (x,0)).mpr (by simp only [Fin.val_zero]; omega)
      exact ⟨c,congrArg Prod.fst hc⟩
    · obtain ⟨c,hc⟩ := (facetSel_occ N j (x,1)).mpr (by simp only [Fin.val_one]; omega)
      exact ⟨c,congrArg Prod.fst hc⟩
  apply labelled_minor (genericSkew N) (normalTerminal j Y) (Z∪Y) (P∪Y) U hc hd hcover
    (fun c => (facetSel N j c).1) (terminalMode j Y) hmodeinj hunitinj
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hp|hy
      · have hh := (mem_pairs j x).mp hp
        obtain ⟨c,he⟩ := (facetSel_occ N j (x,1)).mpr (by simp only [Fin.val_one]; omega)
        exact ⟨c,Or.inl ⟨he ▸ hp,by rw [he]; rfl⟩,congrArg Prod.fst he⟩
      · obtain ⟨c,he⟩ := hcutocc x (hY hy)
        exact ⟨c,Or.inr (he ▸ hy),he⟩
    · rintro ⟨c,hm,he⟩
      rcases hm with ⟨hp,_⟩|hy
      · exact Finset.mem_union_left Y (he ▸ hp)
      · exact Finset.mem_union_right P (he ▸ hy)
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hp|ht
      · have hh := (mem_pairs j x).mp hp
        obtain ⟨c,he⟩ := (facetSel_occ N j (x,0)).mpr (by simp only [Fin.val_zero]; omega)
        refine ⟨c,?_,congrArg Prod.fst he⟩
        simp only [terminalMode,he,Fin.val_zero,show ¬(0:ℕ)=1 from by decide,and_false,false_or]
        exact fun hy => Finset.disjoint_left.mp hPY hp hy
      · obtain ⟨c,he⟩ := hcutocc x (Finset.mem_sdiff.mp ht).1
        have hnp : x∉P := fun hp => Finset.disjoint_left.mp hPT hp (Finset.mem_sdiff.mp ht).1
        refine ⟨c,?_,he⟩
        simp only [terminalMode,he,show x∉pairsIn N j from hnp,false_and,false_or]
        exact (Finset.mem_sdiff.mp ht).2
    · rintro ⟨c,hm,he⟩
      have hnotY : x∉Y := fun hy => hm (Or.inr (he.symm ▸ hy))
      rcases Finset.mem_union.mp (hlabel c) with hp|ht
      · exact Finset.mem_union_left _ (he ▸ hp)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he ▸ ht,hnotY⟩)
  · intro k c hm; simp only [normalTerminal,if_pos hm]
  · intro k c hm; simp only [normalTerminal,if_neg hm,unitColumn]

end OG.Layer3
