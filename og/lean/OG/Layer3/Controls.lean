/- SPDX-License-Identifier: Apache-2.0
   Controls 4 and 9. Rank-two determinant helpers retain layer 0's sorted convention. -/
import OG.Layer3.Combinatorics
import OG.Layer3.Compatibility
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem first_facet_mod_two (N : ℕ) (hN : 2≤N) :
    facetModP N 2 ⟨0,by omega⟩ = 0 := by
  classical
  let j : Fin N := ⟨0,by omega⟩
  let I := cycInterval N 0 N
  let a : Fin (2*N) := ⟨0,by omega⟩
  let b : Fin (2*N) := ⟨1,by omega⟩
  have ha : a∈I := by
    change a∈cycInterval N j.val N
    rw [mem_interval]
    dsimp [a,j]
    omega
  have hb : b∈I := by
    change b∈cycInterval N j.val N
    rw [mem_interval]
    dsimp [b,j]
    omega
  unfold facetModP facet plucker
  change map (Int.castRingHom (ZMod 2)) (if h : I.card=N then _ else _) = 0
  split_ifs with hc
  · rw [RingHom.map_det]
    let u := (I.orderIsoOfFin hc).symm ⟨a,ha⟩
    let v := (I.orderIsoOfFin hc).symm ⟨b,hb⟩
    have huv : u≠v := by
      intro h
      have hh : a=b := by
        simpa [u,v] using congrArg (fun t => ((I.orderIsoOfFin hc) t).val) h
      have hh' := congrArg Fin.val hh
      norm_num [a,b] at hh'
    apply Matrix.det_zero_of_column_eq huv
    intro r
    have hu : ((I.orderIsoOfFin hc) u).val=a := by simp [u]
    have hv : ((I.orderIsoOfFin hc) v).val=b := by simp [v]
    change map (Int.castRingHom (ZMod 2)) ((lift (genericSkew N)) r ((colEquiv N).symm (((I.orderIsoOfFin hc) u).val))) =
      map (Int.castRingHom (ZMod 2)) ((lift (genericSkew N)) r ((colEquiv N).symm (((I.orderIsoOfFin hc) v).val)))
    rw [hu,hv]
    have he : (colEquiv N).symm a=(⟨0,by omega⟩,0) := by
      apply (colEquiv N).injective
      simp [a,colEquiv,finProdFinEquiv]
    have ho : (colEquiv N).symm b=(⟨0,by omega⟩,1) := by
      apply (colEquiv N).injective
      simp [b,colEquiv,finProdFinEquiv]
    rw [he,ho]
    simp only [lift,Fin.val_zero,Fin.val_one,if_true,show ¬(1:ℕ)=0 from by decide,if_false,
      map_add,map_sub]
    have hneg (q : MvPolynomial (SkewVar N) (ZMod 2)) : -q=q := by
      have ht : (2 : MvPolynomial (SkewVar N) (ZMod 2))=0 := by
        simpa only [map_ofNat,map_zero] using congrArg
          (C : ZMod 2 →+* MvPolynomial (SkewVar N) (ZMod 2)) (show (2 : ZMod 2)=0 by decide)
      have hh : q+q=0 := by rw [← two_mul,ht,zero_mul]
      exact (eq_neg_of_add_eq_zero_left hh).symm
    simp only [sub_eq_add_neg,hneg]
  · simp

theorem control4 (N : ℕ) (hN : 2≤N) :
    frobTrace 2 (sModP N 2 ^ (2-1)) ≠ 1 := by
  classical
  have hz : sModP N 2=0 := by
    rw [reduced_product]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,by omega⟩ : Fin N)) (first_facet_mod_two N hN)
  norm_num [hz,frobTrace]

variable {R : Type*} [CommRing R]

theorem two_facet_zero (a : R) : facet (skewTwo a) ⟨0, by decide⟩ = 2*a := by
  let I : Finset (Fin 4) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  have hI : cycInterval 2 0 2 = I := by decide
  have hc : I.card = 2 := by decide
  have h0 : (I.orderIsoOfFin hc (⟨0, by decide⟩ : Fin 2)).val = (⟨0, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  have h1 : (I.orderIsoOfFin hc (⟨1, by decide⟩ : Fin 2)).val = (⟨1, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  unfold facet plucker
  rw [hI, dif_pos hc, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  erw [h0, h1]
  norm_num [lift, skewTwo, colEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring

theorem two_facet_one (a : R) : facet (skewTwo a) ⟨1, by decide⟩ = 1-a^2 := by
  let I : Finset (Fin 4) := {⟨1, by decide⟩, ⟨2, by decide⟩}
  have hI : cycInterval 2 1 2 = I := by decide
  have hc : I.card = 2 := by decide
  have h0 : (I.orderIsoOfFin hc (⟨0, by decide⟩ : Fin 2)).val = (⟨1, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  have h1 : (I.orderIsoOfFin hc (⟨1, by decide⟩ : Fin 2)).val = (⟨2, by decide⟩ : Fin 4) := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp [I, Finset.sort_insert, Finset.sort_singleton]
  unfold facet plucker
  rw [hI, dif_pos hc, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  erw [h0, h1]
  norm_num [lift, skewTwo, colEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring


noncomputable def edgeTwo : SkewVar 2 := ⟨(0,1),by decide⟩

theorem edge_two_unique (e : SkewVar 2) : e=edgeTwo := by
  have h := e.property
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp [edgeTwo] <;> omega

theorem generic_two : genericSkew 2=skewTwo (X edgeTwo : MvPolynomial (SkewVar 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genericSkew,skewTwo,edgeTwo]

theorem S_two : S 2 = 2*X edgeTwo*(1-X edgeTwo^2) := by
  simp only [S,Fin.prod_univ_two,generic_two]
  change facet (skewTwo (X edgeTwo : MvPolynomial (SkewVar 2) ℤ)) ⟨0,by decide⟩ *
    facet (skewTwo (X edgeTwo : MvPolynomial (SkewVar 2) ℤ)) ⟨1,by decide⟩ = _
  rw [two_facet_zero,two_facet_one]

theorem ones_two : ones 2=Finsupp.single edgeTwo 1 := by
  ext e
  rw [edge_two_unique e]
  simp [ones]

theorem cubic_coefficient : (S 2).coeff (Finsupp.single edgeTwo 3) = -2 := by
  rw [S_two]
  have he : (2*X edgeTwo*(1-X edgeTwo^2) : MvPolynomial (SkewVar 2) ℤ) =
      C 2*X edgeTwo-C 2*X edgeTwo^3 := by norm_num; ring
  rw [he]
  rw [C_mul_X_eq_monomial,C_mul_X_pow_eq_monomial,coeff_sub]
  have hne : Finsupp.single edgeTwo 1 ≠ Finsupp.single edgeTwo 3 := by
    intro h
    have hh := congrArg (fun b : SkewVar 2 →₀ ℕ => b edgeTwo) h
    norm_num at hh
  simp only [coeff_monomial,if_neg hne,if_pos rfl]
  norm_num

theorem control9 : ∃ b : SkewVar 2 →₀ ℕ,
    b∈(S 2).support ∧ (∀ e,b e%2=1) ∧ b≠ones 2 := by
  refine ⟨Finsupp.single edgeTwo 3,?_,?_,?_⟩
  · rw [MvPolynomial.mem_support_iff,cubic_coefficient]
    norm_num
  · intro e
    rw [edge_two_unique e]
    norm_num
  · rw [ones_two]
    intro h
    have hh := congrArg (fun b : SkewVar 2 →₀ ℕ => b edgeTwo) h
    norm_num at hh

end OG.Layer3
