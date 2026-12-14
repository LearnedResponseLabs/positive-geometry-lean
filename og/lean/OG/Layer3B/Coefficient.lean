/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.NewtonBookkeeping
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem coeff_product_unique {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (f : ι → MvPolynomial σ ℤ) (v : ι → σ →₀ ℕ)
    (hv : ∀ i,v i∈(f i).support)
    (hunique : ∀ bs : ι → σ →₀ ℕ,(∀ i,bs i∈(f i).support) → (∑ i,bs i)=(∑ i,v i) → bs=v) :
    (∏ i,f i).coeff (∑ i,v i)=∏ i,(f i).coeff (v i) := by
  classical
  have hexp : (∏ i,f i)=∑ bs∈Fintype.piFinset (fun i => (f i).support),
      monomial (∑ i,bs i) (∏ i,(f i).coeff (bs i)) := by
    calc
      _ = ∏ i,∑ b∈(f i).support,monomial b ((f i).coeff b) := by
        apply Finset.prod_congr rfl
        intro i _
        exact as_sum (f i)
      _ = ∑ bs∈Fintype.piFinset (fun i => (f i).support),∏ i,monomial (bs i) ((f i).coeff (bs i)) :=
        Finset.prod_univ_sum _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro bs _
        exact (monomial_sum_prod Finset.univ bs (fun i => (f i).coeff (bs i))).symm
  rw [hexp,coeff_sum,Finset.sum_eq_single v]
  · simp only [coeff_monomial,if_true]
  · intro bs hbs hne
    rw [coeff_monomial]
    apply if_neg
    intro he
    exact hne (hunique bs (Fintype.mem_piFinset.mp hbs) he)
  · intro hn
    exact False.elim (hn (Fintype.mem_piFinset.mpr hv))

theorem facet_matching_coefficient (N : ℕ) (hN : 2≤N) (j : Fin N) :
    (facet (genericSkew N) j).coeff (edgeIndicator (sumClass N j))=2^(pairsIn N j).card ∨
    (facet (genericSkew N) j).coeff (edgeIndicator (sumClass N j)) = -2^(pairsIn N j).card := by
  have hdeg : (edgeIndicator (sumClass N j)).degree=(pairsIn N j).card := by
    rw [← totalDeg_eq_degree,totalDeg_indicator,sum_class_card]
  obtain ⟨ε,hε,he⟩ := lowest_part N hN j
  have hec := congrArg (fun f : MvPolynomial (SkewVar N) ℤ => f.coeff (edgeIndicator (sumClass N j))) he
  rw [coeff_homogeneousComponent,if_pos hdeg] at hec
  rw [show C ε*2^(pairsIn N j).card=C (ε*2^(pairsIn N j).card) by simp,coeff_C_mul] at hec
  have hm := ((minor_degrees N (absent N j) (pairsIn N j) (cut_pairs_count N j).2).2
    (absent_pairs_disjoint N j)).2 _ (matching_minor_support N j)
  rcases hε with hε|hε <;> rcases hm with hm|hm <;> simp_all

theorem core_newton_coefficient_b (N : ℕ) (hN : 2 ≤ N) :
    (S N).coeff (ones N) = 2 ^ N.choose 2 ∨ (S N).coeff (ones N) = -2 ^ N.choose 2 := by
  classical
  have hv (j : Fin N) : edgeIndicator (sumClass N j)∈(facet (genericSkew N) j).support := by
    have hh := (core_newton_lowest_b N hN j).2.2.2.1
    rw [support_homogeneousComponent] at hh
    exact (Finset.mem_filter.mp hh).1
  have hc : (S N).coeff (ones N)=∏ j : Fin N,(facet (genericSkew N) j).coeff (edgeIndicator (sumClass N j)) := by
    rw [← sum_classes_indicator]
    apply coeff_product_unique (fun j : Fin N => facet (genericSkew N) j) (fun j => edgeIndicator (sumClass N j)) hv
    intro bs hbs hsum
    funext j
    apply core_newton_unique_factorization_b N hN bs hbs
    simpa only [sum_classes_indicator] using hsum
  have hsgn (j : Fin N) : ∃ sg : ℤ,(sg=1 ∨ sg = -1) ∧
      (facet (genericSkew N) j).coeff (edgeIndicator (sumClass N j))=sg*2^(pairsIn N j).card := by
    rcases facet_matching_coefficient N hN j with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  choose sg hsg hval using hsgn
  have hu : IsUnit (∏ j : Fin N,sg j) := by
    apply IsUnit.prod_iff.mpr
    intro j _
    rcases hsg j with hj|hj <;> simp [hj]
  have hs := Int.isUnit_iff.mp hu
  rw [hc]
  simp_rw [hval]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum_pairs_card]
  rcases hs with hs|hs
  · exact Or.inl (by rw [hs,one_mul])
  · exact Or.inr (by rw [hs,neg_one_mul])

end OG.Layer3
