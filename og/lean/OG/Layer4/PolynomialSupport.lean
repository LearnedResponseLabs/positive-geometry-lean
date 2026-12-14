/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4.OptimalCut
import OG.Layer4.MovePosition
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

def edgeExponent {E : ℕ} (F : Finset (Fin E)) : Fin E →₀ ℕ := Finsupp.indicator F (fun _ _ => 1)

lemma edgeExponent_apply {E : ℕ} (F : Finset (Fin E)) (e : Fin E) :
    edgeExponent F e=if e ∈ F then 1 else 0 := by simp [edgeExponent,Finsupp.indicator_apply]

lemma edgeExponent_injective {E : ℕ} : Function.Injective (@edgeExponent E) := by
  intro F T he
  ext e
  have hh := congrArg (fun m => m e) he
  simp only [edgeExponent_apply] at hh
  by_cases hf : e ∈ F <;> by_cases ht : e ∈ T <;> simp_all

lemma prod_X_edgeExponent {E : ℕ} (F : Finset (Fin E)) :
    (∏ e ∈ F, (MvPolynomial.X e : MvPolynomial (Fin E) ℤ))=MvPolynomial.monomial (edgeExponent F) 1 := by
  simpa only [pow_one,edgeExponent] using MvPolynomial.prod_X_pow (R := ℤ) (fun _ => 1) F

lemma Z_coeff_edgeExponent {N : ℕ} (G : BGraph N) (S : Finset (Fin G.vertexCount))
    (F : Finset (Fin G.edgeCount)) :
    (Z G S).coeff (edgeExponent F)=if oddVertices G F=S then 1 else 0 := by
  simp only [Z,MvPolynomial.coeff_sum,prod_X_edgeExponent,MvPolynomial.coeff_monomial,
    edgeExponent_injective.eq_iff]
  simp [eq_comm]

lemma Z_support_exists {N : ℕ} (G : BGraph N) (S : Finset (Fin G.vertexCount))
    (m : Fin G.edgeCount →₀ ℕ) (hm : m ∈ (Z G S).support) :
    ∃ F : Finset (Fin G.edgeCount), oddVertices G F=S ∧ m=edgeExponent F := by
  rw [MvPolynomial.mem_support_iff] at hm
  simp only [Z,MvPolynomial.coeff_sum] at hm
  obtain ⟨F,hF,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hodd := (Finset.mem_filter.mp hF).2
  rw [prod_X_edgeExponent,MvPolynomial.coeff_monomial] at hc
  have he : m=edgeExponent F := by by_contra hn; simp [hn,Ne.symm hn] at hc
  exact ⟨F,hodd,he⟩

lemma Z_support_edgeExponent {N : ℕ} (G : BGraph N) (S : Finset (Fin G.vertexCount))
    (F : Finset (Fin G.edgeCount)) (hF : oddVertices G F=S) : edgeExponent F ∈ (Z G S).support := by
  rw [MvPolynomial.mem_support_iff,Z_coeff_edgeExponent,if_pos hF]
  norm_num

lemma weight_edgeExponent {E : ℕ} (N : ℕ) (F : Finset (Fin E)) :
    weight N (edgeExponent F)=∑ e ∈ F, ((N.choose 2)^2+1+(e.val+1)) := by
  unfold weight
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [edgeExponent_apply,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

end OG.L4
