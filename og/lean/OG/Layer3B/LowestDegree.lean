/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.MinorExpansion
import OG.Layer3
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem totalDeg_eq_degree {N : ℕ} (b : SkewVar N →₀ ℕ) : totalDeg b=b.degree := by
  classical
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_apply,Finsupp.sum_fintype]
  · simp [totalDeg]
  · simp

theorem handshake {N : ℕ} (b : SkewVar N →₀ ℕ) : (∑ x : Fin N,vdeg b x)=2*totalDeg b := by
  classical
  unfold vdeg totalDeg
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : e.val.1≠e.val.2 := ne_of_lt e.property
  have hh (x : Fin N) : (if e.val.1=x ∨ e.val.2=x then b e else 0)=
      (if e.val.1=x then b e else 0)+(if e.val.2=x then b e else 0) := by
    by_cases h1 : e.val.1=x <;> by_cases h2 : e.val.2=x <;> simp_all
  simp_rw [hh,Finset.sum_add_distrib]
  simp [two_mul]

theorem minor_total_degree (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card=cols.card)
    (b : SkewVar N →₀ ℕ) (hb : b∈(minorRC (genericSkew N) rows cols).support) :
    totalDeg b=rows.card := by
  classical
  have hh := Finset.sum_congr rfl (fun x (_ : x∈(Finset.univ : Finset (Fin N))) => (minor_degrees N rows cols h).1 b hb x)
  rw [handshake] at hh
  simp only [Finset.sum_add_distrib] at hh
  have hr : (∑ x : Fin N,if x∈rows then (1:ℕ) else 0)=rows.card := by simp
  have hc : (∑ x : Fin N,if x∈cols then (1:ℕ) else 0)=cols.card := by simp
  rw [hr,hc,← h] at hh
  omega

theorem minor_homogeneous (N : ℕ) (rows cols : Finset (Fin N)) (h : rows.card=cols.card) :
    (minorRC (genericSkew N) rows cols).IsHomogeneous rows.card := by
  intro b hb
  change Finsupp.weight (fun _ => 1) b=rows.card
  rw [← Finsupp.degree_eq_weight_one,← totalDeg_eq_degree]
  exact minor_total_degree N rows cols h b (mem_support_iff.mpr hb)

theorem facet_degree_lower (N : ℕ) (hN : 2≤N) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(facet (genericSkew N) j).support) : (pairsIn N j).card ≤ totalDeg b := by
  classical
  have hle : (∑ x : Fin N,if x∈cutPairs N j then 0 else 1) ≤ ∑ x : Fin N,vdeg b x := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x∈cutPairs N j
    · simp [hx]
    · simp only [if_neg hx]
      rw [(degree_profile N hN j b hb x).1 hx]
  have hc : (∑ x : Fin N,if x∈cutPairs N j then (0:ℕ) else 1)+(cutPairs N j).card=N := by
    have hh : (∑ x : Fin N,if x∈cutPairs N j then (1:ℕ) else 0)=(cutPairs N j).card := by simp
    rw [← hh,← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Fin N,(1:ℕ) := by apply Finset.sum_congr rfl;intro x _;split_ifs <;> simp
      _ = N := by simp
  rw [handshake] at hle
  have hcount := (cut_pairs_count N j).1
  omega

end OG.Layer3
