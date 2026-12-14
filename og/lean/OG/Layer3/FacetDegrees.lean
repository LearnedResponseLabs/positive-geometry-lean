/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.FacetWeights
import OG.Layer3.Combinatorics
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

noncomputable def selectionMatrix {N : ℕ} (sel : Fin N → Col N) :
    Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ) := fun r c => lift (genericSkew N) r (sel c)

theorem label_cases {N : ℕ} (sel : Fin N → Col N) (x c : Fin N) (h : (sel c).1=x) :
    sel c=(x,0) ∨ sel c=(x,1) := by
  have hh : (sel c).2.val=0 ∨ (sel c).2.val=1 := by omega
  rcases hh with hh|hh
  · left
    exact Prod.ext h (Fin.ext hh)
  · right
    exact Prod.ext h (Fin.ext hh)

theorem selection_absent_degree {N : ℕ} (sel : Fin N → Col N) (x : Fin N)
    (h0 : ¬∃ c,sel c=(x,0)) (h1 : ¬∃ c,sel c=(x,1)) :
    IsWeightedHomogeneous (incidenceZ x) (selectionMatrix sel).det 1 := by
  classical
  have hh := det_homogeneous (incidenceZ x) (selectionMatrix sel)
    (fun r => if r=x then 1 else 0) (fun _ => 0) (by
      intro r c
      have hne : (sel c).1≠x := by
        intro he
        rcases label_cases sel x c he with he|he
        · exact h0 ⟨c,he⟩
        · exact h1 ⟨c,he⟩
      simpa [selectionMatrix] using ordinary_lift_weight x r (sel c) hne)
  simpa using hh

theorem selection_paired_degree {N : ℕ} (sel : Fin N → Col N) (hinj : Function.Injective sel)
    (x u v : Fin N) (hu : sel u=(x,0)) (hv : sel v=(x,1)) :
    IsWeightedHomogeneous (incidenceZ x) (selectionMatrix sel).det 1 := by
  classical
  have huv : u≠v := by
    intro h
    have hh := hu.symm.trans ((congrArg sel h).trans hv)
    have ht := congrArg (fun c : Col N => c.2.val) hh
    norm_num at ht
  apply paired_columns_degree (selectionMatrix sel) x u v huv
  · intro r
    simp [selectionMatrix,hu,lift,unitColumn]
  · intro r
    simp [selectionMatrix,hv,lift,unitColumn]
  · intro r c hcu hcv
    have hne : (sel c).1≠x := by
      intro he
      rcases label_cases sel x c he with he|he
      · exact hcu (hinj (he.trans hu.symm))
      · exact hcv (hinj (he.trans hv.symm))
    exact ordinary_lift_weight x r (sel c) hne

theorem selection_single_degree {N : ℕ} (sel : Fin N → Col N) (hinj : Function.Injective sel)
    (x u : Fin N) (h : Fin 2) (hu : sel u=(x,h))
    (hm : ∀ c,c≠u → (sel c).1≠x) :
    ∀ b∈(selectionMatrix sel).det.support,vdeg b x=0 ∨ vdeg b x=2 := by
  classical
  let a : Fin N → MvPolynomial (SkewVar N) ℤ := fun r =>
    if h.val=0 then genericSkew N r x else -genericSkew N r x
  apply single_column_profile (selectionMatrix sel) x u a
  · intro r
    by_cases hz : h.val=0
    · simpa only [a,if_pos hz] using skew_column_weight x r
    · rw [show a r = -genericSkew N r x by simp [a,hz]]
      exact (weightedHomogeneousSubmodule ℤ (incidenceZ x) _).neg_mem (skew_column_weight x r)
  · intro r
    simp only [selectionMatrix,hu,lift,unitColumn,a]
    split_ifs <;> simp_all [sub_eq_add_neg]
  · intro r c hcu
    exact ordinary_lift_weight x r (sel c) (hm c hcu)

theorem selected_profile {N : ℕ} (sel : Fin N → Col N) (hinj : Function.Injective sel)
    (x : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(selectionMatrix sel).det.support) :
    (¬((∃ c,sel c=(x,0)) ∧ ¬∃ c,sel c=(x,1)) ∧
      ¬(¬(∃ c,sel c=(x,0)) ∧ ∃ c,sel c=(x,1)) → vdeg b x=1) ∧
    ((((∃ c,sel c=(x,0)) ∧ ¬∃ c,sel c=(x,1)) ∨
      (¬(∃ c,sel c=(x,0)) ∧ ∃ c,sel c=(x,1))) → vdeg b x=0 ∨ vdeg b x=2) := by
  classical
  by_cases h0 : ∃ c,sel c=(x,0)
  · by_cases h1 : ∃ c,sel c=(x,1)
    · obtain ⟨u,hu⟩ := h0
      obtain ⟨v,hv⟩ := h1
      have hh := selection_paired_degree sel hinj x u v hu hv (MvPolynomial.mem_support_iff.mp hb)
      rw [incidenceZ_weight] at hh
      have hh' : vdeg b x=1 := by exact_mod_cast hh
      simpa [show ∃ c,sel c=(x,0) from ⟨u,hu⟩,show ∃ c,sel c=(x,1) from ⟨v,hv⟩] using hh'
    · obtain ⟨u,hu⟩ := h0
      have hm (c : Fin N) (hcu : c≠u) : (sel c).1≠x := by
        intro he
        rcases label_cases sel x c he with he|he
        · exact hcu (hinj (he.trans hu.symm))
        · exact h1 ⟨c,he⟩
      have hh := selection_single_degree sel hinj x u 0 hu hm b hb
      simpa [show ∃ c,sel c=(x,0) from ⟨u,hu⟩,h1] using hh
  · by_cases h1 : ∃ c,sel c=(x,1)
    · obtain ⟨u,hu⟩ := h1
      have hm (c : Fin N) (hcu : c≠u) : (sel c).1≠x := by
        intro he
        rcases label_cases sel x c he with he|he
        · exact h0 ⟨c,he⟩
        · exact hcu (hinj (he.trans hu.symm))
      have hh := selection_single_degree sel hinj x u 1 hu hm b hb
      simpa [h0,show ∃ c,sel c=(x,1) from ⟨u,hu⟩] using hh
    · have hh := selection_absent_degree sel x h0 h1 (MvPolynomial.mem_support_iff.mp hb)
      rw [incidenceZ_weight] at hh
      have hh' : vdeg b x=1 := by exact_mod_cast hh
      simpa [h0,h1] using hh'

theorem selection_mem {N : ℕ} (I : Finset (Fin (2*N))) (hc : I.card=N) (q : Col N) :
    (∃ c : Fin N,(colEquiv N).symm (I.orderEmbOfFin hc c)=q) ↔ colEquiv N q∈I := by
  constructor
  · rintro ⟨c,he⟩
    have hh : I.orderEmbOfFin hc c=colEquiv N q := by
      simpa only [Equiv.apply_symm_apply] using congrArg (colEquiv N) he
    rw [← hh]
    exact (I.orderIsoOfFin hc c).property
  · intro hq
    refine ⟨(I.orderIsoOfFin hc).symm ⟨colEquiv N q,hq⟩,?_⟩
    change (colEquiv N).symm (((I.orderIsoOfFin hc) ((I.orderIsoOfFin hc).symm ⟨colEquiv N q,hq⟩)).val)=q
    simp

theorem core_degree_profile (N : ℕ) (hN : 2≤N) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(facet (genericSkew N) j).support) (x : Fin N) :
    (x∉cutPairs N j → vdeg b x=1) ∧ (x∈cutPairs N j → vdeg b x=0 ∨ vdeg b x=2) := by
  classical
  unfold facet plucker at hb
  split_ifs at hb with hc
  · let I := cycInterval N j.val N
    let sel : Fin N → Col N := fun c => (colEquiv N).symm (I.orderEmbOfFin hc c)
    have hinj : Function.Injective sel := (colEquiv N).symm.injective.comp (I.orderEmbOfFin hc).injective
    have hb' : b∈(selectionMatrix sel).det.support := hb
    have hh := selected_profile sel hinj x b hb'
    have hpos0 : colEquiv N (x,0)=(⟨2*x.val,by omega⟩ : Fin (2*N)) := by
      apply Fin.ext
      simp [colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    have hpos1 : colEquiv N (x,1)=(⟨2*x.val+1,by omega⟩ : Fin (2*N)) := by
      apply Fin.ext
      simp [colEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
    have h0 : (∃ c,sel c=(x,0)) ↔ (⟨2*x.val,by omega⟩ : Fin (2*N))∈I := by
      rw [← hpos0]
      exact selection_mem I hc (x,0)
    have h1 : (∃ c,sel c=(x,1)) ↔ (⟨2*x.val+1,by omega⟩ : Fin (2*N))∈I := by
      rw [← hpos1]
      exact selection_mem I hc (x,1)
    simp only [cutPairs,upperCut,lowerCut,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [h0,h1,not_or] using hh
  · simp at hb

end OG.Layer3
