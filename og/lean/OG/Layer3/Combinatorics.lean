/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3Defs
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.Layer3

theorem mem_interval {N : ℕ} (j : Fin N) (x : Fin (2*N)) :
    x ∈ cycInterval N j.val N ↔ j.val ≤ x.val ∧ x.val < j.val + N := by
  simp only [cycInterval, Finset.mem_filter, Finset.mem_univ, true_and, Raw.step]
  by_cases h : j.val ≤ x.val
  · have he : x.val + 2*N - j.val = (x.val-j.val) + 2*N := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem mem_pairs {N : ℕ} (j k : Fin N) :
    k ∈ pairsIn N j ↔ j.val ≤ 2*k.val ∧ 2*k.val+1 < j.val+N := by
  simp only [pairsIn,Finset.mem_filter,Finset.mem_univ,true_and,mem_interval]
  omega

theorem core_cut_pairs_location (N : ℕ) (j k : Fin N) :
    (k ∈ lowerCut N j ↔ 2 * k.val + 1 = j.val) ∧
      (k ∈ upperCut N j ↔ 2 * k.val = j.val + N - 1) := by
  simp only [lowerCut,upperCut,Finset.mem_filter,Finset.mem_univ,true_and,mem_interval]
  constructor <;> omega

theorem card_odd_fiber (N a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 2*N) :
    (Finset.univ.filter fun k : Fin N => 2*k.val+1=a).card = a%2 := by
  by_cases h : a%2=0
  · have hz : (Finset.univ.filter fun k : Fin N => 2*k.val+1=a) = ∅ := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      omega
    rw [hz,Finset.card_empty,h]
  · have hmod : a%2=1 := by omega
    rw [hmod]
    apply Finset.card_eq_one.mpr
    refine ⟨⟨a/2, by omega⟩, ?_⟩
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.ext_iff]
    omega

theorem pair_card_formula (N : ℕ) (j : Fin N) :
    (pairsIn N j).card = (j.val+N)/2 - (j.val+1)/2 := by
  let lo := (j.val+1)/2
  let hi := (j.val+N)/2
  have he : pairsIn N j = Finset.univ.filter (fun k : Fin N => lo ≤ k.val ∧ k.val < hi) := by
    ext k
    simp only [mem_pairs,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp [lo,hi]
    omega
  rw [he]
  calc
    _ = (Finset.Ico lo hi).card := by
      apply Finset.card_bij (fun k _ => k.val)
      · intro k hk
        simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico] using hk
      · intro a ha b hb hab
        exact Fin.ext hab
      · intro b hb
        have hb' := Finset.mem_Ico.mp hb
        refine ⟨⟨b, by dsimp [hi] at hb'; omega⟩, ?_, rfl⟩
        simpa using hb'
    _ = hi-lo := Nat.card_Ico lo hi

theorem cut_card_formula (N : ℕ) (j : Fin N) :
    (cutPairs N j).card = j.val%2+(j.val+N)%2 := by
  have hu : upperCut N j = Finset.univ.filter (fun k : Fin N => 2*k.val+1=j.val+N) := by
    ext k
    simp only [(core_cut_pairs_location N j k).2,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have hv : lowerCut N j = Finset.univ.filter (fun k : Fin N => 2*k.val+1=j.val) := by
    ext k
    simp only [(core_cut_pairs_location N j k).1,Finset.mem_filter,Finset.mem_univ,true_and]
  have hd : Disjoint (upperCut N j) (lowerCut N j) := by
    rw [Finset.disjoint_left]
    intro k hk hl
    have := (core_cut_pairs_location N j k).1.mp hl
    have := (core_cut_pairs_location N j k).2.mp hk
    omega
  rw [cutPairs,Finset.card_union_of_disjoint hd,hu,hv]
  have huc := card_odd_fiber N (j.val+N) (by omega) (by omega)
  by_cases hj : j.val=0
  · have hvc : (Finset.univ.filter fun k : Fin N => 2*k.val+1=j.val) = ∅ := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      omega
    rw [hvc,Finset.card_empty,huc,hj]
    omega
  · rw [huc,card_odd_fiber N j.val (by omega) (by omega)]
    omega

theorem core_cut_pairs_count (N : ℕ) (j : Fin N) :
    N = 2 * (pairsIn N j).card + (cutPairs N j).card ∧ (absent N j).card = (pairsIn N j).card := by
  have hcount : N = 2*(pairsIn N j).card+(cutPairs N j).card := by
    rw [pair_card_formula,cut_card_formula]
    omega
  refine ⟨hcount,?_⟩
  have hd : Disjoint (pairsIn N j) (cutPairs N j) := by
    rw [Finset.disjoint_left]
    intro k hk ht
    have hp := (mem_pairs j k).mp hk
    simp only [cutPairs,Finset.mem_union] at ht
    rcases ht with ht|ht
    · have := (core_cut_pairs_location N j k).2.mp ht
      omega
    · have := (core_cut_pairs_location N j k).1.mp ht
      omega
  rw [absent,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,Finset.card_union_of_disjoint hd]
  omega

theorem mem_cut_mod {N : ℕ} (j k : Fin N) :
    k ∈ cutPairs N j ↔ (2*k.val+1)%N=j.val := by
  simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j k).1,
    (core_cut_pairs_location N j k).2]
  have hn : 0<N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  by_cases h : 2*k.val+1<N
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have he : 2*k.val+1 = (2*k.val+1-N)+N := by omega
    have hlt : 2*k.val+1-N<N := by omega
    conv_rhs => rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
    omega

theorem core_cut_pairs_once (N : ℕ) (k : Fin N) :
    (Finset.univ.filter fun j : Fin N => k ∈ cutPairs N j).card = 1 := by
  have hn : 0<N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  apply Finset.card_eq_one.mpr
  refine ⟨⟨(2*k.val+1)%N,Nat.mod_lt _ hn⟩,?_⟩
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_cut_mod,Finset.mem_singleton,Fin.ext_iff]
  omega

theorem core_sum_class_partition (N : ℕ) (e : SkewVar N) :
    (Finset.univ.filter fun j : Fin N => e ∈ sumClass N j).card = 1 := by
  have hn : 0<N := by have := e.val.1.isLt; omega
  apply Finset.card_eq_one.mpr
  refine ⟨⟨(e.val.1.val+e.val.2.val+1)%N,Nat.mod_lt _ hn⟩,?_⟩
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,sumClass,Finset.mem_singleton,Fin.ext_iff]
  omega

theorem mem_absent {N : ℕ} (j k : Fin N) :
    k ∈ absent N j ↔ 2*k.val+1<j.val ∨ j.val+N≤2*k.val := by
  simp only [absent,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,
    cutPairs,mem_pairs,(core_cut_pairs_location N j k).1,(core_cut_pairs_location N j k).2]
  omega

theorem sum_mod_iff {N : ℕ} (j x y : Fin N) :
    (x.val+y.val+1)%N=j.val ↔ x.val+y.val+1=j.val ∨ x.val+y.val+1=j.val+N := by
  by_cases h : x.val+y.val+1<N
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have he : x.val+y.val+1=(x.val+y.val+1-N)+N := by omega
    have hlt : x.val+y.val+1-N<N := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hlt]
    omega

theorem class_crosses {N : ℕ} (j : Fin N) (e : SkewVar N) (he : e ∈ sumClass N j) :
    (e.val.1 ∈ pairsIn N j ∧ e.val.2 ∈ absent N j) ∨
      (e.val.2 ∈ pairsIn N j ∧ e.val.1 ∈ absent N j) := by
  simp only [sumClass,Finset.mem_filter,Finset.mem_univ,true_and] at he
  rw [sum_mod_iff] at he
  simp only [mem_pairs,mem_absent]
  have hlt : e.val.1.val<e.val.2.val := e.property
  rcases he with he|he <;> omega

theorem class_incident_unique {N : ℕ} (j x : Fin N) (hx : x ∉ cutPairs N j) :
    ∃! e : SkewVar N, e ∈ sumClass N j ∧ (e.val.1=x ∨ e.val.2=x) := by
  have hn : 0<N := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hcut : ¬(2*x.val=j.val+N-1 ∨ 2*x.val+1=j.val) := by
    simpa only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,
      (core_cut_pairs_location N j x).2] using hx
  let y : Fin N := ⟨if x.val<j.val then j.val-1-x.val else j.val+N-1-x.val, by
    split_ifs <;> omega⟩
  have hsum : x.val+y.val+1=j.val ∨ x.val+y.val+1=j.val+N := by
    dsimp [y]
    split_ifs <;> omega
  have hne : x≠y := by
    intro hh
    have hh' := congrArg Fin.val hh
    omega
  have unique (a b c d : Fin N) (hab : a<b) (hcd : c<d)
      (hs1 : a.val+b.val+1=j.val ∨ a.val+b.val+1=j.val+N)
      (hs2 : c.val+d.val+1=j.val ∨ c.val+d.val+1=j.val+N)
      (h1 : a=x ∨ b=x) (h2 : c=x ∨ d=x) : a=c ∧ b=d := by
    simp only [Fin.ext_iff] at *
    rcases hs1 with hs1|hs1 <;> rcases hs2 with hs2|hs2 <;>
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> constructor <;> omega
  by_cases hxy : x<y
  · refine ⟨⟨(x,y),hxy⟩,?_,?_⟩
    · constructor
      · simpa only [sumClass,Finset.mem_filter,Finset.mem_univ,true_and,sum_mod_iff] using hsum
      · exact Or.inl rfl
    · intro e he
      have hs := (sum_mod_iff j e.val.1 e.val.2).mp (Finset.mem_filter.mp he.1).2
      obtain ⟨ha,hb⟩ := unique e.val.1 e.val.2 x y e.property hxy hs hsum he.2 (Or.inl rfl)
      exact Subtype.ext (Prod.ext ha hb)
  · have hyx : y<x := lt_of_le_of_ne (le_of_not_gt hxy) hne.symm
    refine ⟨⟨(y,x),hyx⟩,?_,?_⟩
    · constructor
      · simp only [sumClass,Finset.mem_filter,Finset.mem_univ,true_and,sum_mod_iff]
        omega
      · exact Or.inr rfl
    · intro e he
      have hs := (sum_mod_iff j e.val.1 e.val.2).mp (Finset.mem_filter.mp he.1).2
      have hsum' : y.val+x.val+1=j.val ∨ y.val+x.val+1=j.val+N := by omega
      obtain ⟨ha,hb⟩ := unique e.val.1 e.val.2 y x e.property hyx hs hsum' he.2 (Or.inr rfl)
      exact Subtype.ext (Prod.ext ha hb)

theorem core_sum_class_matching (N : ℕ) (j : Fin N) :
    (∀ e ∈ sumClass N j, (e.val.1 ∈ pairsIn N j ∧ e.val.2 ∈ absent N j) ∨
        (e.val.2 ∈ pairsIn N j ∧ e.val.1 ∈ absent N j)) ∧
    ∀ x ∈ pairsIn N j ∪ absent N j,
      ((sumClass N j).filter fun e => e.val.1 = x ∨ e.val.2 = x).card = 1 := by
  refine ⟨fun e he => class_crosses j e he,?_⟩
  intro x hx
  have hnot : x∉cutPairs N j := by
    simp only [Finset.mem_union,mem_pairs,mem_absent] at hx
    simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,
      (core_cut_pairs_location N j x).2]
    omega
  obtain ⟨e,he,hu⟩ := class_incident_unique j x hnot
  apply Finset.card_eq_one.mpr
  refine ⟨e,?_⟩
  ext a
  simp only [Finset.mem_filter,Finset.mem_singleton]
  exact ⟨fun ha => hu a ha,fun ha => ha ▸ he⟩

theorem core_sum_class_card (N : ℕ) (j : Fin N) : (sumClass N j).card = (pairsIn N j).card := by
  let label : SkewVar N → Fin N := fun e => if e.val.1∈pairsIn N j then e.val.1 else e.val.2
  have label_mem (e : SkewVar N) (he : e∈sumClass N j) : label e∈pairsIn N j := by
    obtain h|h := class_crosses j e he
    · simp [label,h.1]
    · by_cases hh : e.val.1∈pairsIn N j
      · simp [label,hh]
      · simp [label,hh,h.1]
  have incident (e : SkewVar N) : e.val.1=label e ∨ e.val.2=label e := by
    dsimp [label]
    split_ifs <;> simp
  apply Finset.card_bij (fun e _ => label e)
  · exact fun e he => label_mem e he
  · intro a ha b hb heq
    have hnot : label a ∉ cutPairs N j := by
      have hh := (mem_pairs j (label a)).mp (label_mem a ha)
      simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j (label a)).1,
        (core_cut_pairs_location N j (label a)).2]
      omega
    obtain ⟨e,he,hu⟩ := class_incident_unique j (label a) hnot
    exact (hu a ⟨ha,incident a⟩).trans (hu b ⟨hb,heq ▸ incident b⟩).symm
  · intro x hx
    have hnot : x ∉ cutPairs N j := by
      have hh := (mem_pairs j x).mp hx
      simp only [cutPairs,Finset.mem_union,(core_cut_pairs_location N j x).1,
        (core_cut_pairs_location N j x).2]
      omega
    obtain ⟨e,he,hu⟩ := class_incident_unique j x hnot
    refine ⟨e,he.1,?_⟩
    have hc := class_crosses j e he.1
    have hp := label_mem e he.1
    dsimp [label]
    split_ifs with hh
    · rcases he.2 with he|he
      · exact he
      · rcases hc with hc|hc
        · have ha := (mem_absent j e.val.2).mp hc.2
          have hb := (mem_pairs j e.val.2).mp (he ▸ hx)
          omega
        · have ha := (mem_absent j e.val.1).mp hc.2
          have hb := (mem_pairs j e.val.1).mp hh
          omega
    · rcases he.2 with he|he
      · exact False.elim (hh (he ▸ hx))
      · exact he

end OG.Layer3
