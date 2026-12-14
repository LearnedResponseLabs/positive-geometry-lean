/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.Coefficient
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem ones_in_support (N : ℕ) (hN : 2≤N) : ones N∈(S N).support := by
  rw [mem_support_iff]
  rcases core_newton_coefficient_b N hN with h|h
  · rw [h];exact pow_ne_zero _ (by norm_num)
  · rw [h];exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))

theorem support_degree_lower (N : ℕ) (hN : 2≤N) (b : SkewVar N →₀ ℕ) (hb : b∈(S N).support) :
    N.choose 2≤totalDeg b := by
  obtain ⟨bs,hbs,he⟩ := support_product_exists Finset.univ (fun j : Fin N => facet (genericSkew N) j) b hb
  rw [he,totalDeg_sum,← sum_pairs_card]
  apply Finset.sum_le_sum
  intro j _
  exact facet_degree_lower N hN j (bs j) (hbs j (Finset.mem_univ _))

theorem support_minimal_weight (N : ℕ) (hN : 2≤N) (b : SkewVar N →₀ ℕ) (hb : b∈(S N).support)
    (hd : totalDeg b=N.choose 2) (hne : b≠ones N) : weight b<weight (ones N) := by
  classical
  obtain ⟨bs,hbs,he⟩ := support_product_exists Finset.univ (fun j : Fin N => facet (genericSkew N) j) b hb
  have hbs' (j) := hbs j (Finset.mem_univ j)
  have hdeg := tuple_minimal N hN bs hbs' (by rw [← he];exact hd)
  have hlow (j) := facet_low_mem N j (bs j) (hbs' j) (hdeg j)
  have hex : ∃ j,bs j≠edgeIndicator (sumClass N j) := by
    by_contra hn
    push_neg at hn
    apply hne
    rw [he]
    simp_rw [hn]
    exact sum_classes_indicator N
  rw [he,weight_sum,← sum_classes_indicator N,weight_sum]
  apply Finset.sum_lt_sum
  · intro i _;exact facet_low_weight_le N hN i (bs i) (hlow i)
  · obtain ⟨j,hj⟩ := hex
    exact ⟨j,Finset.mem_univ _,(core_newton_lowest_b N hN j).2.2.2.2 (bs j) (hlow j) hj⟩

noncomputable def scoreBound (N : ℕ) : ℤ :=
  1+∑ b∈(S N).support,max (weight b-weight (ones N)) 0

noncomputable def newtonScore {N : ℕ} (b : SkewVar N →₀ ℕ) : ℤ :=
  weight b-scoreBound N*(totalDeg b : ℤ)

theorem scoreBound_pos (N : ℕ) : 0<scoreBound N := by
  have hh : 0≤∑ b∈(S N).support,max (weight b-weight (ones N)) 0 := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  unfold scoreBound
  omega

theorem score_weight_bound (N : ℕ) (b : SkewVar N →₀ ℕ) (hb : b∈(S N).support) :
    weight b-weight (ones N)<scoreBound N := by
  have hh : max (weight b-weight (ones N)) 0≤∑ c∈(S N).support,max (weight c-weight (ones N)) 0 :=
    Finset.single_le_sum (f:=fun c => max (weight c-weight (ones N)) 0) (fun _ _ => le_max_right _ _) hb
  have hle := le_max_left (weight b-weight (ones N)) 0
  unfold scoreBound
  omega

theorem support_score_strict (N : ℕ) (hN : 2≤N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(S N).support) (hne : b≠ones N) : newtonScore b<newtonScore (ones N) := by
  have hdeg := support_degree_lower N hN b hb
  by_cases heq : totalDeg b=N.choose 2
  · have hw := support_minimal_weight N hN b hb heq hne
    unfold newtonScore
    rw [totalDeg_ones,heq]
    omega
  · have hgap : (N.choose 2 : ℤ)+1≤(totalDeg b : ℤ) := by exact_mod_cast (show N.choose 2+1≤totalDeg b by omega)
    have hm := scoreBound_pos N
    have hw := score_weight_bound N b hb
    unfold newtonScore
    rw [totalDeg_ones]
    nlinarith [mul_nonneg (le_of_lt hm) (sub_nonneg.mpr hgap)]

theorem newtonScore_sum {N : ℕ} {ι : Type*} (s : Finset ι) (b : ι → SkewVar N →₀ ℕ) :
    newtonScore (∑ i∈s,b i)=∑ i∈s,newtonScore (b i) := by
  simp only [newtonScore,totalDeg_sum,weight_sum,Nat.cast_sum,Finset.mul_sum,Finset.sum_sub_distrib]

theorem newtonScore_smul {N : ℕ} (e : ℕ) (b : SkewVar N →₀ ℕ) : newtonScore (e • b)=(e:ℤ)*newtonScore b := by
  simp only [newtonScore,totalDeg_smul,weight_smul,Nat.cast_mul]
  ring

theorem support_score_le (N : ℕ) (hN : 2≤N) (b : SkewVar N →₀ ℕ) (hb : b∈(S N).support) :
    newtonScore b≤newtonScore (ones N) := by
  by_cases he : b=ones N
  · rw [he]
  · exact le_of_lt (support_score_strict N hN b hb he)

theorem power_tuple_unique (N e : ℕ) (hN : 2≤N) (bs : Fin e → SkewVar N →₀ ℕ)
    (hbs : ∀ i,bs i∈(S N).support) (hsum : (∑ i,bs i)=e • ones N) : ∀ i,bs i=ones N := by
  have hs : (∑ i,newtonScore (bs i))=∑ _i : Fin e,newtonScore (ones N) := by
    rw [← newtonScore_sum,hsum,newtonScore_smul]
    simp
  intro i
  by_contra hn
  have hlt : (∑ i,newtonScore (bs i))<∑ _i : Fin e,newtonScore (ones N) := by
    apply Finset.sum_lt_sum
    · intro j _;exact support_score_le N hN (bs j) (hbs j)
    · exact ⟨i,Finset.mem_univ _,support_score_strict N hN (bs i) (hbs i) hn⟩
  omega

end OG.Layer3
