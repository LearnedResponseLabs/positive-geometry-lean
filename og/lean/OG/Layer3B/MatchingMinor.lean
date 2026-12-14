/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.LowestPart
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

def classMate {N : ℕ} (j : Fin N) (x : Fin N) : Fin N :=
  ⟨if x.val<j.val then j.val-1-x.val else j.val+N-1-x.val,by split_ifs <;> omega⟩

theorem classMate_sum {N : ℕ} (j : Fin N) (x : Fin N) :
    x.val+(classMate j x).val+1=j.val ∨ x.val+(classMate j x).val+1=j.val+N := by
  dsimp [classMate];split_ifs <;> omega

theorem classMate_involutive {N : ℕ} (j : Fin N) : Function.Involutive (classMate j) := by
  intro x
  apply Fin.ext
  dsimp [classMate]
  split_ifs <;> omega

theorem classMate_absent {N : ℕ} (j : Fin N) (x : Fin N) (hx : x∈pairsIn N j) :
    classMate j x∈absent N j := by
  have hp := (mem_pairs j x).mp hx
  rw [mem_absent]
  dsimp [classMate];split_ifs <;> omega

theorem classMate_pairs {N : ℕ} (j : Fin N) (x : Fin N) (hx : x∈absent N j) :
    classMate j x∈pairsIn N j := by
  have hp := (mem_absent j x).mp hx
  rw [mem_pairs]
  dsimp [classMate];split_ifs <;> omega

noncomputable def matchingEquiv {N : ℕ} (j : Fin N) :
    {x // x∈pairsIn N j} ≃ {x // x∈absent N j} where
  toFun x := ⟨classMate j x.val,classMate_absent j x.val x.property⟩
  invFun x := ⟨classMate j x.val,classMate_pairs j x.val x.property⟩
  left_inv x := Subtype.ext (classMate_involutive j x.val)
  right_inv x := Subtype.ext (classMate_involutive j x.val)

theorem minor_term_support (N : ℕ) (rows cols : Finset (Fin N)) (hc : cols.card=rows.card)
    (hd : Disjoint rows cols) (π : Equiv.Perm (Fin rows.card))
    (hdis : ∀ i j,rows.orderEmbOfFin rfl i≠cols.orderEmbOfFin hc j) :
    determinantExponent (fun z => sortedEdge (rows.orderEmbOfFin rfl z.1) (cols.orderEmbOfFin hc z.2) (hdis z.1 z.2)) π
      ∈ (minorRC (genericSkew N) rows cols).support := by
  classical
  let r := rows.orderEmbOfFin rfl
  let c := cols.orderEmbOfFin hc
  let f := fun z : Fin rows.card × Fin rows.card => sortedEdge (r z.1) (c z.2) (hdis z.1 z.2)
  have hf : Function.Injective f := bipartite_edges_injective r c r.injective c.injective hdis
  let E := determinantExponent f
  let u : Equiv.Perm (Fin rows.card) → ℤˣ := fun s => s.sign*∏ i,entryUnit (r (s i)) (c i)
  have hp : minorRC (genericSkew N) rows cols=∑ s,monomial (E s) (u s : ℤ) := by
    rw [minorRC,dif_pos hc]
    exact disjoint_determinant_expansion r c hdis
  rw [hp,signed_monomials_support E (determinant_exponent_injective f hf) u]
  exact Finset.mem_image.mpr ⟨π,Finset.mem_univ _,rfl⟩

theorem matching_minor_support (N : ℕ) (j : Fin N) :
    edgeIndicator (sumClass N j) ∈ (minorRC (genericSkew N) (absent N j) (pairsIn N j)).support := by
  classical
  let R := absent N j
  let Cc := pairsIn N j
  have hc : Cc.card=R.card := (cut_pairs_count N j).2.symm
  have hd : Disjoint R Cc := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp)
  let r := R.orderEmbOfFin rfl
  let c := Cc.orderEmbOfFin hc
  have hdis (i k : Fin R.card) : r i≠c k := by
    intro he
    have hk : c k∈Cc := (Cc.orderIsoOfFin hc k).property
    rw [← he] at hk
    exact Finset.disjoint_left.mp hd (R.orderIsoOfFin rfl i).property hk
  let π : Equiv.Perm (Fin R.card) := (Cc.orderIsoOfFin hc).toEquiv |>.trans (matchingEquiv j) |>.trans (R.orderIsoOfFin rfl).toEquiv.symm
  have hmate (i : Fin R.card) : r (π i)=classMate j (c i) := by
    change ((R.orderIsoOfFin rfl) ((R.orderIsoOfFin rfl).symm ((matchingEquiv j) ((Cc.orderIsoOfFin hc) i)))).val=_
    rw [OrderIso.apply_symm_apply]
    rfl
  let f := fun z : Fin R.card × Fin R.card => sortedEdge (r z.1) (c z.2) (hdis z.1 z.2)
  let edge := fun i => f (π i,i)
  have hf : Function.Injective f := bipartite_edges_injective r c r.injective c.injective hdis
  have hedge : Function.Injective edge := by
    intro i k h
    exact congrArg Prod.snd (hf h)
  have heclass (i : Fin R.card) : edge i∈sumClass N j := by
    have hs := classMate_sum j (c i)
    have hs' : (r (π i)).val+(c i).val+1=j.val ∨ (r (π i)).val+(c i).val+1=j.val+N := by rw [hmate];omega
    dsimp [edge,f,sortedEdge]
    split_ifs <;> simp only [sumClass,Finset.mem_filter,Finset.mem_univ,true_and,sum_mod_iff] <;> omega
  have himage : Finset.univ.image edge=sumClass N j := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact heclass i
    · rw [Finset.card_image_of_injective _ hedge,Finset.card_univ,Fintype.card_fin,sum_class_card]
      exact le_of_eq hc
  have hexp : determinantExponent f π=edgeIndicator (sumClass N j) := by
    ext e
    change (∑ i : Fin R.card,Finsupp.single (edge i) 1) e=edgeIndicator (sumClass N j) e
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
    rw [← himage]
    by_cases hh : ∃ i,edge i=e
    · obtain ⟨i,rfl⟩ := hh
      simp [edgeIndicator,hedge.eq_iff]
    · have hn (i) : edge i≠e := fun he => hh ⟨i,he⟩
      simp [edgeIndicator,hn,Finset.mem_image,hh]
  rw [← hexp]
  exact minor_term_support N R Cc hc hd π hdis

end OG.Layer3
