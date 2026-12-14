/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.MinorDegrees
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

def incidenceZ {N : ℕ} (x : Fin N) (e : SkewVar N) : ℤ := (incidence x e : ℤ)

theorem incidenceZ_weight {N : ℕ} (x : Fin N) (b : SkewVar N →₀ ℕ) :
    Finsupp.weight (incidenceZ x) b=(vdeg b x : ℤ) := by
  classical
  rw [Finsupp.weight_apply,Finsupp.sum_fintype]
  · simp only [incidenceZ,vdeg,Nat.cast_sum,incidence,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  · intro e
    simp

theorem entry_homogeneousZ {N : ℕ} (x i j : Fin N) :
    IsWeightedHomogeneous (incidenceZ x) (genericSkew N i j)
      ((if i=x then 1 else 0)+(if j=x then 1 else 0) : ℤ) := by
  intro b hb
  have hh := entry_homogeneous x i j hb
  rw [incidence_weight] at hh
  rw [incidenceZ_weight,hh]
  simp

theorem det_homogeneous {σ : Type*} [DecidableEq σ] {N : ℕ}
    (w : σ → ℤ) (M : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ))
    (rowDeg colDeg : Fin N → ℤ)
    (hm : ∀ r c, IsWeightedHomogeneous w (M r c) (rowDeg r+colDeg c)) :
    IsWeightedHomogeneous w M.det ((∑ r,rowDeg r)+(∑ c,colDeg c)) := by
  classical
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro s _
  have hh : (∑ i, (rowDeg (s i)+colDeg i))=(∑ r,rowDeg r)+(∑ c,colDeg c) := by
    rw [Finset.sum_add_distrib,Equiv.sum_comp s rowDeg]
  rw [← hh]
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun i => M (s i) i)
    (fun i => rowDeg (s i)+colDeg i) (fun i _ => hm _ _)
  change IsWeightedHomogeneous w ((s.sign : ℤ) • _) _
  exact (weightedHomogeneousSubmodule ℤ w _).smul_mem _ hp

theorem pair_column_reduction {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (u v : n) (huv : u≠v) (e a : n → R)
    (hu : ∀ r,M r u=e r+a r) (hv : ∀ r,M r v=e r-a r) :
    M.det = -2*((M.updateCol u e).updateCol v a).det := by
  have hadd : (fun r => M r u+M r v)=(2:R) • e := by
    ext r
    simp only [Pi.smul_apply,smul_eq_mul,hu,hv]
    ring
  have hop := Matrix.det_updateCol_add_self M huv
  rw [hadd,Matrix.det_updateCol_smul] at hop
  let B := M.updateCol u e
  have hvB : B.updateCol v (e+(-1:R) • a)=B := by
    ext r c
    by_cases hcv : c=v
    · subst c
      simp [B,Matrix.updateCol_apply,huv.symm,hv,sub_eq_add_neg]
    · simp [Matrix.updateCol_apply,hcv]
  have hz : (B.updateCol v e).det=0 := by
    apply Matrix.det_zero_of_column_eq huv
    intro r
    simp [B,Matrix.updateCol_apply,huv]
  have heq : B.det = -(B.updateCol v a).det := by
    conv_lhs => rw [← hvB,Matrix.det_updateCol_add,Matrix.det_updateCol_smul]
    rw [hz]
    ring
  change 2*B.det=M.det at hop
  rw [heq] at hop
  dsimp [B] at hop
  linear_combination -hop

noncomputable def unitColumn {N : ℕ} (x r : Fin N) : MvPolynomial (SkewVar N) ℤ := if r=x then 1 else 0

theorem unit_column_weight {N : ℕ} (x r : Fin N) :
    IsWeightedHomogeneous (incidenceZ x) (unitColumn x r) ((if r=x then 1 else 0)-1 : ℤ) := by
  classical
  by_cases h : r=x
  · subst r
    simpa [unitColumn] using isWeightedHomogeneous_one ℤ (incidenceZ x)
  · simpa [unitColumn,h] using isWeightedHomogeneous_zero ℤ (incidenceZ x) (-1)

theorem skew_column_weight {N : ℕ} (x r : Fin N) :
    IsWeightedHomogeneous (incidenceZ x) (genericSkew N r x) ((if r=x then 1 else 0)+1 : ℤ) := by
  simpa using entry_homogeneousZ x r x

theorem ordinary_lift_weight {N : ℕ} (x r : Fin N) (c : Col N) (hc : c.1≠x) :
    IsWeightedHomogeneous (incidenceZ x) (lift (genericSkew N) r c) (if r=x then 1 else 0 : ℤ) := by
  classical
  have ha : IsWeightedHomogeneous (incidenceZ x) (genericSkew N r c.1) (if r=x then 1 else 0 : ℤ) := by
    simpa only [if_neg hc,add_zero] using entry_homogeneousZ x r c.1
  have he : IsWeightedHomogeneous (incidenceZ x)
      (if r=c.1 then (1 : MvPolynomial (SkewVar N) ℤ) else 0) (if r=x then 1 else 0 : ℤ) := by
    by_cases h : r=c.1
    · subst r
      simpa [hc] using isWeightedHomogeneous_one ℤ (incidenceZ x)
    · simpa [h] using isWeightedHomogeneous_zero ℤ (incidenceZ x) (if r=x then 1 else 0)
  by_cases h : c.2.val=0
  · rw [lift,if_pos h]
    exact he.add ha
  · rw [lift,if_neg h]
    simpa only [sub_eq_add_neg] using he.add ((weightedHomogeneousSubmodule ℤ (incidenceZ x) _).neg_mem ha)

theorem one_column_degree {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ)) (x u : Fin N)
    (v : Fin N → MvPolynomial (SkewVar N) ℤ) (d : ℤ)
    (hv : ∀ r,IsWeightedHomogeneous (incidenceZ x) (v r) ((if r=x then 1 else 0)+d : ℤ))
    (hm : ∀ r c,c≠u → IsWeightedHomogeneous (incidenceZ x) (M r c) (if r=x then 1 else 0 : ℤ)) :
    IsWeightedHomogeneous (incidenceZ x) (M.updateCol u v).det (1+d) := by
  classical
  have hh := det_homogeneous (incidenceZ x) (M.updateCol u v)
    (fun r => if r=x then 1 else 0) (fun c => if c=u then d else 0) (by
      intro r c
      by_cases h : c=u
      · subst c
        simpa using hv r
      · simpa [Matrix.updateCol_apply,h] using hm r c h)
  simpa using hh

theorem paired_columns_degree {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ)) (x u v : Fin N) (huv : u≠v)
    (hu : ∀ r,M r u=unitColumn x r+genericSkew N r x)
    (hv : ∀ r,M r v=unitColumn x r-genericSkew N r x)
    (hm : ∀ r c,c≠u → c≠v → IsWeightedHomogeneous (incidenceZ x) (M r c) (if r=x then 1 else 0 : ℤ)) :
    IsWeightedHomogeneous (incidenceZ x) M.det 1 := by
  classical
  rw [pair_column_reduction M u v huv (unitColumn x) (fun r => genericSkew N r x) hu hv]
  let D := (M.updateCol u (unitColumn x)).updateCol v (fun r => genericSkew N r x)
  have hh := det_homogeneous (incidenceZ x) D (fun r => if r=x then 1 else 0)
    (fun c => if c=u then -1 else if c=v then 1 else 0) (by
      intro r c
      by_cases hcv : c=v
      · subst c
        simpa [D,huv.symm] using skew_column_weight x r
      · by_cases hcu : c=u
        · subst c
          simpa [D,hcv,sub_eq_add_neg] using unit_column_weight x r
        · simpa [D,hcv,hcu] using hm r c hcu hcv)
  have hsum : (∑ c : Fin N,if c=u then (-1:ℤ) else if c=v then 1 else 0)=0 := by
    have he (c : Fin N) : (if c=u then (-1:ℤ) else if c=v then 1 else 0)=
        (if c=u then (-1:ℤ) else 0)+(if c=v then 1 else 0) := by
      split_ifs <;> simp_all
    simp_rw [he]
    simp [Finset.sum_add_distrib]
  have hh' : IsWeightedHomogeneous (incidenceZ x) D.det 1 := by simpa [hsum] using hh
  simpa [D] using hh'.C_mul (-2)

theorem single_column_profile {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (SkewVar N) ℤ)) (x u : Fin N)
    (a : Fin N → MvPolynomial (SkewVar N) ℤ)
    (ha : ∀ r,IsWeightedHomogeneous (incidenceZ x) (a r) ((if r=x then 1 else 0)+1 : ℤ))
    (hu : ∀ r,M r u=unitColumn x r+a r)
    (hm : ∀ r c,c≠u → IsWeightedHomogeneous (incidenceZ x) (M r c) (if r=x then 1 else 0 : ℤ)) :
    ∀ b∈M.det.support,vdeg b x=0 ∨ vdeg b x=2 := by
  classical
  have heq : M.updateCol u (unitColumn x+a)=M := by
    ext r c
    by_cases h : c=u
    · subst c
      simp [hu]
    · simp [h]
  have hd : M.det=(M.updateCol u (unitColumn x)).det+(M.updateCol u a).det := by
    conv_lhs => rw [← heq,Matrix.det_updateCol_add]
  have hzero : IsWeightedHomogeneous (incidenceZ x) (M.updateCol u (unitColumn x)).det 0 := by
    simpa using one_column_degree M x u (unitColumn x) (-1) (fun r => by
      simpa [sub_eq_add_neg] using unit_column_weight x r) hm
  have htwo : IsWeightedHomogeneous (incidenceZ x) (M.updateCol u a).det 2 := by
    simpa using one_column_degree M x u a 1 ha hm
  intro b hb
  rw [hd] at hb
  have hh := Finset.mem_union.mp (MvPolynomial.support_add hb)
  rcases hh with hh|hh
  · left
    have ht := hzero (MvPolynomial.mem_support_iff.mp hh)
    rw [incidenceZ_weight] at ht
    exact_mod_cast ht
  · right
    have ht := htwo (MvPolynomial.mem_support_iff.mp hh)
    rw [incidenceZ_weight] at ht
    exact_mod_cast ht

end OG.Layer3
