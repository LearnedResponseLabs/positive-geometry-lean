/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.DegreeDichotomy
import OG.Layer3.MinorDistinct
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open BigOperators MvPolynomial
namespace OG.Layer3

theorem ones_apply (N : ℕ) (e : SkewVar N) : ones N e=1 := by simp [ones]

theorem vdeg_ones (N : ℕ) (x : Fin N) : vdeg (ones N) x=N-1 := by
  classical
  have he : vdeg (ones N) x=(Finset.univ.filter fun e : SkewVar N => e.val.1=x ∨ e.val.2=x).card := by
    simp only [vdeg,ones_apply,Finset.card_filter]
  rw [he]
  let other : SkewVar N → Fin N := fun e => if e.val.1=x then e.val.2 else e.val.1
  have hc : (Finset.univ.filter fun e : SkewVar N => e.val.1=x ∨ e.val.2=x).card =
      (Finset.univ.erase x).card := by
    apply Finset.card_bij (fun e _ => other e)
    · intro e he
      have hi := (Finset.mem_filter.mp he).2
      have hl := e.property
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      by_cases h : e.val.1=x
      · simp only [other,if_pos h]
        intro hh
        rw [h,hh] at hl
        exact lt_irrefl _ hl
      · simpa only [other,if_neg h] using h
    · intro a ha b hb he
      have hia := (Finset.mem_filter.mp ha).2
      have hib := (Finset.mem_filter.mp hb).2
      have hla := a.property
      have hlb := b.property
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;>
        rcases hia with hia|hia <;> rcases hib with hib|hib <;>
        dsimp [other] at he <;> split_ifs at he <;> simp_all only [Fin.ext_iff] <;> omega
    · intro y hy
      have hne : x≠y := (Finset.mem_erase.mp hy).1.symm
      refine ⟨sortedEdge x y hne,?_,?_⟩
      · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases hxy : x<y <;> simp [sortedEdge,hxy]
      · by_cases hxy : x<y <;> simp [sortedEdge,other,hxy,hne.symm]
  rw [hc]
  simp

theorem vdeg_lower {N : ℕ} (b : SkewVar N →₀ ℕ) (e : SkewVar N) : b e≤vdeg b e.val.1 := by
  classical
  have hh := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i : SkewVar N => if i.val.1=e.val.1 ∨ i.val.2=e.val.1 then b i else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  simpa [vdeg] using hh

theorem core_trace_vacuity (N p : ℕ) (hN : 2≤N) (hp : 3≤p) (hodd : p%2=1)
    (bs : Fin (p-1) → SkewVar N →₀ ℕ) (hbs : ∀ t,bs t∈(S N).support)
    (hcong : ∀ e,(∑ t,bs t) e%p=p-1) : ∑ t,bs t=(p-1) • ones N := by
  classical
  let B := ∑ t,bs t
  let c := Finsupp.mapRange (fun v => v/p) (Nat.zero_div p) B
  have hB : B=(p-1) • ones N+p • c := by
    ext e
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,ones_apply,mul_one]
    change B e=(p-1)+p*(B e/p)
    have hh := Nat.mod_add_div (B e) p
    rw [hcong] at hh
    exact hh.symm
  have hcdeg (x : Fin N) : vdeg c x=0 := by
    let k := (Finset.univ.filter fun t : Fin (p-1) => vdeg (bs t) x=N+1).card
    have hk : k≤p-1 := by
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    have hper (t : Fin (p-1)) : vdeg (bs t) x=(N-1)+(if vdeg (bs t) x=N+1 then 2 else 0) := by
      have hh := core_degree_dichotomy N hN (bs t) (hbs t) x
      split_ifs <;> omega
    have hs : (∑ t : Fin (p-1),vdeg (bs t) x)=(p-1)*(N-1)+2*k := by
      calc
        _ = ∑ t : Fin (p-1),((N-1)+(if vdeg (bs t) x=N+1 then 2 else 0)) :=
          Finset.sum_congr rfl (fun t _ => hper t)
        _ = _ := by
          rw [Finset.sum_add_distrib]
          have hh : (∑ t : Fin (p-1),if vdeg (bs t) x=N+1 then (2:ℕ) else 0)=2*k := by
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const,smul_eq_mul,k]
            omega
          rw [hh]
          simp
    have hv : vdeg B x=(p-1)*(N-1)+p*vdeg c x := by
      rw [hB,vdeg_add,vdeg_smul,vdeg_smul,vdeg_ones]
    have hs' : vdeg B x=(p-1)*(N-1)+2*k := by
      rw [vdeg_sum]
      exact hs
    have heq : p*vdeg c x=2*k := by omega
    have hlt : p*vdeg c x<p*2 := by rw [heq];omega
    have hdlt : vdeg c x<2 := (Nat.mul_lt_mul_left (show 0<p by omega)).mp hlt
    have hpar := congrArg (fun n : ℕ => n%2) heq
    simp [Nat.mul_mod,hodd] at hpar
    omega
  have hc : c=0 := by
    ext e
    have hh := vdeg_lower c e
    rw [hcdeg] at hh
    simp only [Finsupp.zero_apply]
    omega
  rw [hc,smul_zero,add_zero] at hB
  exact hB

end OG.Layer3
