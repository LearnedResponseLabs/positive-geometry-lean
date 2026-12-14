/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.Lowest
import OG.PairCount
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem totalDeg_sum {N : ℕ} {ι : Type*} (s : Finset ι) (b : ι → SkewVar N →₀ ℕ) :
    totalDeg (∑ i∈s,b i)=∑ i∈s,totalDeg (b i) := by
  classical
  simp only [totalDeg,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]

theorem totalDeg_smul {N : ℕ} (e : ℕ) (b : SkewVar N →₀ ℕ) : totalDeg (e • b)=e*totalDeg b := by
  simp only [totalDeg,Finsupp.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem weight_sum {N : ℕ} {ι : Type*} (s : Finset ι) (b : ι → SkewVar N →₀ ℕ) :
    weight (∑ i∈s,b i)=∑ i∈s,weight (b i) := by
  classical
  simp only [weight,Finsupp.finsetSum_apply,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem weight_smul {N : ℕ} (e : ℕ) (b : SkewVar N →₀ ℕ) : weight (e • b)=(e:ℤ)*weight b := by
  simp only [weight,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul,Finset.mul_sum,mul_assoc]

theorem edgeIndicator_apply {N : ℕ} (E : Finset (SkewVar N)) (e : SkewVar N) :
    edgeIndicator E e=if e∈E then 1 else 0 := by simp [edgeIndicator]

theorem sum_classes_indicator (N : ℕ) : (∑ j : Fin N,edgeIndicator (sumClass N j))=ones N := by
  classical
  ext e
  simp only [Finsupp.finsetSum_apply,ones_apply,edgeIndicator_apply]
  have hh := sum_class_partition N e
  simpa only [Finset.card_filter] using hh

theorem totalDeg_indicator {N : ℕ} (E : Finset (SkewVar N)) : totalDeg (edgeIndicator E)=E.card := by
  classical
  simp [totalDeg,edgeIndicator]

theorem sum_pairs_card (N : ℕ) : (∑ j : Fin N,(pairsIn N j).card)=N.choose 2 := by
  exact pair_count_sum N

theorem totalDeg_ones (N : ℕ) : totalDeg (ones N)=N.choose 2 := by
  rw [← sum_classes_indicator,totalDeg_sum]
  simp only [totalDeg_indicator,sum_class_card,sum_pairs_card]

theorem facet_low_mem (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(facet (genericSkew N) j).support) (hd : totalDeg b=(pairsIn N j).card) :
    b∈(homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support := by
  rw [support_homogeneousComponent]
  exact Finset.mem_filter.mpr ⟨hb,(totalDeg_eq_degree b).symm.trans hd⟩

theorem tuple_minimal (N : ℕ) (hN : 2≤N) (bs : Fin N → SkewVar N →₀ ℕ)
    (hbs : ∀ j,bs j∈(facet (genericSkew N) j).support)
    (hdeg : totalDeg (∑ j,bs j)=N.choose 2) : ∀ j,totalDeg (bs j)=(pairsIn N j).card := by
  have hl (j) : (pairsIn N j).card≤totalDeg (bs j) := facet_degree_lower N hN j _ (hbs j)
  have hs : (∑ j : Fin N,totalDeg (bs j))=∑ j : Fin N,(pairsIn N j).card := by
    rw [← totalDeg_sum,hdeg,sum_pairs_card]
  intro j
  by_contra hn
  have hstrict : (∑ j : Fin N,(pairsIn N j).card)<∑ j : Fin N,totalDeg (bs j) := by
    apply Finset.sum_lt_sum
    · intro i _;exact hl i
    · exact ⟨j,Finset.mem_univ _,by have := hl j;omega⟩
  omega

theorem facet_low_weight_le (N : ℕ) (hN : 2≤N) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(homogeneousComponent (pairsIn N j).card (facet (genericSkew N) j)).support) :
    weight b≤weight (edgeIndicator (sumClass N j)) := by
  by_cases he : b=edgeIndicator (sumClass N j)
  · rw [he]
  · exact le_of_lt ((core_newton_lowest_b N hN j).2.2.2.2 b hb he)

theorem core_newton_unique_factorization_b (N : ℕ) (hN : 2 ≤ N) (bs : Fin N → (SkewVar N →₀ ℕ))
    (hbs : ∀ j, bs j ∈ (facet (genericSkew N) j).support) (hsum : ∑ j, bs j = ones N) :
    ∀ j, bs j = edgeIndicator (sumClass N j) := by
  have hdeg := tuple_minimal N hN bs hbs (by rw [hsum,totalDeg_ones])
  have hlow (j) := facet_low_mem N j (bs j) (hbs j) (hdeg j)
  have hs : (∑ j,weight (bs j))=∑ j : Fin N,weight (edgeIndicator (sumClass N j)) := by
    rw [← weight_sum,← weight_sum,hsum,sum_classes_indicator]
  intro j
  by_contra hn
  have hstrict : (∑ j,weight (bs j))<∑ j : Fin N,weight (edgeIndicator (sumClass N j)) := by
    apply Finset.sum_lt_sum
    · intro i _; exact facet_low_weight_le N hN i (bs i) (hlow i)
    · exact ⟨j,Finset.mem_univ _,(core_newton_lowest_b N hN j).2.2.2.2 (bs j) (hlow j) hn⟩
  omega

end OG.Layer3
