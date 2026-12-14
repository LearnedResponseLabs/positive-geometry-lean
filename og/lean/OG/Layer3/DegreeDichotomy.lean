/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.FacetDegrees
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
open scoped Pointwise
namespace OG.Layer3

theorem support_product_exists {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (b : σ →₀ ℕ)
    (hb : b∈(∏ i∈s,f i).support) :
    ∃ bs : ι → (σ →₀ ℕ),(∀ i∈s,bs i∈(f i).support) ∧ b=∑ i∈s,bs i := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    simp only [Finset.prod_empty,MvPolynomial.support_one,Finset.mem_singleton] at hb
    refine ⟨fun _ => 0,by simp,?_⟩
    simpa using hb
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hb
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.mem_add.mp ((MvPolynomial.support_mul _ _) hb)
    obtain ⟨bs,hbs,he⟩ := ih v hv
    refine ⟨Function.update bs a u,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi|hi
      · subst i
        simpa using hu
      · have hne : i≠a := by intro h;subst i;exact ha hi
        simpa [Function.update,hne] using hbs i hi
    · rw [Finset.sum_insert ha,Function.update_self]
      have hh : (∑ i∈s,Function.update bs a u i)=∑ i∈s,bs i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i≠a := by intro h;subst i;exact ha hi
        simp [Function.update,hne]
      rw [hh,← he]
      exact huv.symm

theorem vdeg_add {N : ℕ} (a b : SkewVar N →₀ ℕ) (x : Fin N) :
    vdeg (a+b) x=vdeg a x+vdeg b x := by
  rw [← incidence_weight,← incidence_weight,← incidence_weight,map_add]

theorem vdeg_smul {N : ℕ} (n : ℕ) (a : SkewVar N →₀ ℕ) (x : Fin N) :
    vdeg (n • a) x=n*vdeg a x := by
  rw [← incidence_weight,← incidence_weight,map_nsmul,smul_eq_mul]

theorem vdeg_sum {ι : Type*} {N : ℕ} (s : Finset ι) (a : ι → SkewVar N →₀ ℕ) (x : Fin N) :
    vdeg (∑ i∈s,a i) x=∑ i∈s,vdeg (a i) x := by
  rw [← incidence_weight,map_sum]
  simp only [incidence_weight]

theorem core_degree_dichotomy (N : ℕ) (hN : 2≤N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(S N).support) (x : Fin N) : vdeg b x=N-1 ∨ vdeg b x=N+1 := by
  classical
  obtain ⟨bs,hbs,he⟩ := support_product_exists Finset.univ (fun j : Fin N => facet (genericSkew N) j) b hb
  obtain ⟨j0,hj0⟩ := Finset.card_eq_one.mp (core_cut_pairs_once N x)
  have hjcut : x∈cutPairs N j0 := by
    have hm : j0∈Finset.univ.filter (fun j : Fin N => x∈cutPairs N j) := by rw [hj0];simp
    exact (Finset.mem_filter.mp hm).2
  have hother (j : Fin N) (hj : j≠j0) : vdeg (bs j) x=1 := by
    apply (core_degree_profile N hN j (bs j) (hbs j (Finset.mem_univ j)) x).1
    intro hx
    have hm : j∈Finset.univ.filter (fun j : Fin N => x∈cutPairs N j) := by simp [hx]
    rw [hj0] at hm
    exact hj (Finset.mem_singleton.mp hm)
  have hcut := (core_degree_profile N hN j0 (bs j0) (hbs j0 (Finset.mem_univ j0)) x).2 hjcut
  rw [he,vdeg_sum]
  have hs : (∑ j : Fin N,vdeg (bs j) x)=vdeg (bs j0) x+(N-1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j0)]
    have hh : (∑ j∈Finset.univ.erase j0,vdeg (bs j) x)=N-1 := by
      calc
        _ = ∑ _j∈Finset.univ.erase j0,(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hother j (Finset.mem_erase.mp hj).1
        _ = _ := by simp
    rw [hh]
    omega
  rw [hs]
  omega

end OG.Layer3
