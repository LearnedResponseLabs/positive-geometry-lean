/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.MinorDegrees
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

noncomputable def sortedEdge {N : ℕ} (a b : Fin N) (h : a≠b) : SkewVar N :=
  if hab : a<b then ⟨(a,b),hab⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

theorem bipartite_edges_injective {N k : ℕ} (r c : Fin k → Fin N)
    (hr : Function.Injective r) (hc : Function.Injective c) (hd : ∀ i j,r i≠c j) :
    Function.Injective (fun z : Fin k × Fin k => sortedEdge (r z.1) (c z.2) (hd z.1 z.2)) := by
  intro z w he
  have hp := congrArg Subtype.val he
  dsimp [sortedEdge] at hp
  split_ifs at hp with h1 h2
  · exact Prod.ext (hr (congrArg Prod.fst hp)) (hc (congrArg Prod.snd hp))
  · exact False.elim (hd z.1 w.2 (congrArg Prod.fst hp))
  · exact False.elim (hd w.1 z.2 (congrArg Prod.fst hp).symm)
  · exact Prod.ext (hr (congrArg Prod.snd hp)) (hc (congrArg Prod.fst hp))

noncomputable def determinantExponent {σ : Type*} [DecidableEq σ] {k : ℕ}
    (f : Fin k × Fin k → σ) (s : Equiv.Perm (Fin k)) : σ →₀ ℕ :=
  ∑ i : Fin k,Finsupp.single (f (s i,i)) 1

theorem determinant_exponent_injective {σ : Type*} [DecidableEq σ] {k : ℕ}
    (f : Fin k × Fin k → σ) (hf : Function.Injective f) :
    Function.Injective (determinantExponent f) := by
  classical
  intro s t he
  apply Equiv.ext
  intro i
  have hval : determinantExponent f s (f (s i,i))=1 := by
    simp only [determinantExponent,Finsupp.finsetSum_apply,Finsupp.single_apply,hf.eq_iff,Prod.mk.injEq]
    have hsum : (∑ x : Fin k,if s x=s i ∧ x=i then (1:ℕ) else 0)=1 := by simp
    exact hsum
  rw [he] at hval
  have hex : ∃ j : Fin k,f (t j,j)=f (s i,i) := by
    by_contra h
    have hz : determinantExponent f t (f (s i,i))=0 := by
      simp only [determinantExponent,Finsupp.finsetSum_apply,Finsupp.single_apply]
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun hh => h ⟨j,hh⟩)
    omega
  obtain ⟨j,hj⟩ := hex
  have hp := hf hj
  have hji : j=i := congrArg Prod.snd hp
  subst j
  exact (congrArg Prod.fst hp).symm

theorem signed_monomials_coeff {σ ι : Type*} [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (E : ι → σ →₀ ℕ) (hE : Function.Injective E) (u : ι → ℤˣ) (i : ι) :
    (∑ j,monomial (E j) (u j : ℤ)).coeff (E i)=(u i : ℤ) := by
  classical
  simp [MvPolynomial.coeff_sum,coeff_monomial,hE.eq_iff]

theorem signed_monomials_support {σ ι : Type*} [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (E : ι → σ →₀ ℕ) (hE : Function.Injective E) (u : ι → ℤˣ) :
    (∑ j,monomial (E j) (u j : ℤ)).support=Finset.univ.image E := by
  classical
  ext b
  simp only [MvPolynomial.mem_support_iff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro hb
    by_contra h
    apply hb
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial,if_neg (fun hh => h ⟨j,hh⟩)]
  · rintro ⟨i,hi⟩
    rw [← hi,signed_monomials_coeff E hE u i]
    exact Units.ne_zero _

noncomputable def entryUnit {N : ℕ} (a b : Fin N) : ℤˣ := if a<b then 1 else -1

theorem entry_monomial {N : ℕ} (a b : Fin N) (h : a≠b) :
    genericSkew N a b=monomial (Finsupp.single (sortedEdge a b h) 1) (entryUnit a b : ℤ) := by
  classical
  by_cases hab : a<b
  · simp [genericSkew,sortedEdge,entryUnit,hab,X]
  · have hba : b<a := lt_of_le_of_ne (le_of_not_gt hab) h.symm
    simp [genericSkew,sortedEdge,entryUnit,hab,hba,X]

theorem disjoint_determinant_expansion {N k : ℕ} (r c : Fin k → Fin N)
    (hd : ∀ i j,r i≠c j) :
    ((genericSkew N).submatrix r c).det = ∑ s : Equiv.Perm (Fin k),
      monomial (determinantExponent (fun z => sortedEdge (r z.1) (c z.2) (hd z.1 z.2)) s)
        ((s.sign * ∏ i,entryUnit (r (s i)) (c i) : ℤˣ) : ℤ) := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro s _
  have hm (i : Fin k) := entry_monomial (r (s i)) (c i) (hd (s i) i)
  simp only [Matrix.submatrix_apply,hm,determinantExponent,Units.val_mul,Units.coe_prod]
  rw [show (s.sign : ℤ) * (∏ i : Fin k, (entryUnit (r (s i)) (c i) : ℤ)) =
    (s.sign : ℤ) • (∏ i : Fin k, (entryUnit (r (s i)) (c i) : ℤ)) by rfl,
    (monomial _).map_smul]
  rw [monomial_sum_prod]
  simp only [Units.smul_def]

theorem core_minor_degrees (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card=cols.card) :
    (∀ b ∈ (minorRC (genericSkew N) rows cols).support,∀ x : Fin N,
      vdeg b x=(if x∈rows then 1 else 0)+(if x∈cols then 1 else 0)) ∧
    (Disjoint rows cols →
      (minorRC (genericSkew N) rows cols).support.card=rows.card.factorial ∧
      ∀ b ∈ (minorRC (genericSkew N) rows cols).support,
        (minorRC (genericSkew N) rows cols).coeff b=1 ∨
        (minorRC (genericSkew N) rows cols).coeff b = -1) := by
  classical
  refine ⟨minor_degree_profile N rows cols h,?_⟩
  intro hd
  let r := rows.orderEmbOfFin rfl
  let c := cols.orderEmbOfFin h.symm
  have hdis (i j : Fin rows.card) : r i≠c j := by
    intro he
    have hr : r i∈rows := (rows.orderIsoOfFin rfl i).property
    have hc : c j∈cols := (cols.orderIsoOfFin h.symm j).property
    exact Finset.disjoint_left.mp hd hr (he.symm ▸ hc)
  let f : Fin rows.card × Fin rows.card → SkewVar N := fun z => sortedEdge (r z.1) (c z.2) (hdis z.1 z.2)
  have hf : Function.Injective f := bipartite_edges_injective r c r.injective c.injective hdis
  let E := determinantExponent f
  let u : Equiv.Perm (Fin rows.card) → ℤˣ := fun s => s.sign*∏ i,entryUnit (r (s i)) (c i)
  have hE : Function.Injective E := determinant_exponent_injective f hf
  have hpoly : minorRC (genericSkew N) rows cols=∑ s,monomial (E s) (u s : ℤ) := by
    rw [minorRC,dif_pos h.symm]
    exact disjoint_determinant_expansion r c hdis
  have hs : (minorRC (genericSkew N) rows cols).support=Finset.univ.image E := by
    rw [hpoly,signed_monomials_support E hE u]
  refine ⟨?_,?_⟩
  · rw [hs,Finset.card_image_of_injective _ hE,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  · intro b hb
    rw [hs] at hb
    obtain ⟨s,_,he⟩ := Finset.mem_image.mp hb
    rw [← he,hpoly,signed_monomials_coeff E hE u s]
    exact Int.isUnit_iff.mp (u s).isUnit

end OG.Layer3
