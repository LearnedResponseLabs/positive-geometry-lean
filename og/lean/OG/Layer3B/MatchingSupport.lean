/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.MatchingMinor
import OG.Layer3B.EdgeDefect
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

def CrossEdge {N : ℕ} (j : Fin N) (e : SkewVar N) : Prop :=
  (e.val.1∈pairsIn N j ∧ e.val.2∈absent N j) ∨ (e.val.2∈pairsIn N j ∧ e.val.1∈absent N j)

theorem absent_pairs_disjoint (N : ℕ) (j : Fin N) : Disjoint (absent N j) (pairsIn N j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hp
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hp)

theorem minor_cross (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(minorRC (genericSkew N) (absent N j) (pairsIn N j)).support)
    (e : SkewVar N) (hbe : b e≠0) : CrossEdge j e := by
  classical
  let R := absent N j
  let P := pairsIn N j
  have hc : P.card=R.card := (cut_pairs_count N j).2.symm
  let r := R.orderEmbOfFin rfl
  let c := P.orderEmbOfFin hc
  have hdis (i k : Fin R.card) : r i≠c k := by
    intro he
    have hk : c k∈P := (P.orderIsoOfFin hc k).property
    rw [← he] at hk
    exact Finset.disjoint_left.mp (absent_pairs_disjoint N j) (R.orderIsoOfFin rfl i).property hk
  let f := fun z : Fin R.card × Fin R.card => sortedEdge (r z.1) (c z.2) (hdis z.1 z.2)
  have hf : Function.Injective f := bipartite_edges_injective r c r.injective c.injective hdis
  let E := determinantExponent f
  let u : Equiv.Perm (Fin R.card) → ℤˣ := fun s => s.sign*∏ i,entryUnit (r (s i)) (c i)
  have hp : minorRC (genericSkew N) R P=∑ s,monomial (E s) (u s : ℤ) := by
    rw [minorRC,dif_pos hc]
    exact disjoint_determinant_expansion r c hdis
  rw [hp,signed_monomials_support E (determinant_exponent_injective f hf) u] at hb
  obtain ⟨π,_,rfl⟩ := Finset.mem_image.mp hb
  have hedge (i : Fin R.card) : CrossEdge j (f (π i,i)) := by
    have hr : r (π i)∈R := (R.orderIsoOfFin rfl (π i)).property
    have hc : c i∈P := (P.orderIsoOfFin hc i).property
    dsimp [f,sortedEdge,CrossEdge]
    split_ifs
    · exact Or.inr ⟨hc,hr⟩
    · exact Or.inl ⟨hc,hr⟩
  by_contra he
  apply hbe
  simp only [E,determinantExponent,Finsupp.finsetSum_apply,Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro hh
  exact he (hh ▸ hedge i)

theorem class_support_unique (N : ℕ) (j : Fin N) (b : SkewVar N →₀ ℕ)
    (hb : b∈(minorRC (genericSkew N) (absent N j) (pairsIn N j)).support)
    (hclass : ∀ e, b e≠0 → e∈sumClass N j) : b=edgeIndicator (sumClass N j) := by
  classical
  ext e
  by_cases he : e∈sumClass N j
  · have hc := class_crosses j e he
    have hnot : e.val.1∉cutPairs N j := by
      intro ht
      rcases hc with hc|hc
      · exact Finset.disjoint_left.mp (pairs_cut_disjoint N j) hc.1 ht
      · exact (Finset.mem_sdiff.mp hc.2).2 (Finset.mem_union_right _ ht)
    obtain ⟨z,hz,hu⟩ := class_incident_unique j e.val.1 hnot
    have hother (f : SkewVar N) (hne : f≠e) :
        (if f.val.1=e.val.1 ∨ f.val.2=e.val.1 then b f else 0)=0 := by
      split_ifs with hi
      · by_contra hbf
        have hfe := (hu f ⟨hclass f hbf,hi⟩).trans (hu e ⟨he,Or.inl rfl⟩).symm
        exact hne hfe
      · rfl
    have hv : vdeg b e.val.1=b e := by
      unfold vdeg
      rw [Finset.sum_eq_single e]
      · simp
      · intro f _ hne;exact hother f hne
      · simp
    have hh := (minor_degrees N (absent N j) (pairsIn N j) (cut_pairs_count N j).2).1 b hb e.val.1
    have hone : vdeg b e.val.1=1 := by
      rcases hc with hc|hc
      · have hn : e.val.1∉absent N j := fun ha => Finset.disjoint_left.mp (absent_pairs_disjoint N j) ha hc.1
        simpa only [if_pos hc.1,if_neg hn,zero_add] using hh
      · have hn : e.val.1∉pairsIn N j := fun hp => Finset.disjoint_left.mp (absent_pairs_disjoint N j) hc.2 hp
        simpa only [if_pos hc.2,if_neg hn,add_zero] using hh
    rw [hv] at hone
    simpa [edgeIndicator,he] using hone
  · have hz : b e=0 := by by_contra hn;exact he (hclass e hn)
    simp [edgeIndicator,he,hz]

theorem potential_handshake (N : ℕ) (b : SkewVar N →₀ ℕ) (u : Fin N → ℤ) :
    (∑ x : Fin N,(vdeg b x : ℤ)*u x) =
      ∑ e : SkewVar N,(b e : ℤ)*(u e.val.1+u e.val.2) := by
  classical
  have hpoint (x : Fin N) : (vdeg b x : ℤ)*u x =
      ∑ e : SkewVar N,(b e : ℤ)*(if e.val.1=x ∨ e.val.2=x then u x else 0) := by
    simp only [vdeg,Nat.cast_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum]
  congr 1
  have he : e.val.1≠e.val.2 := ne_of_lt e.property
  have hsplit (x : Fin N) : (if e.val.1=x ∨ e.val.2=x then u x else 0) =
      (if e.val.1=x then u x else 0)+(if e.val.2=x then u x else 0) := by
    by_cases h1 : e.val.1=x <;> by_cases h2 : e.val.2=x <;> simp_all
  simp_rw [hsplit,Finset.sum_add_distrib]
  simp

end OG.Layer3
