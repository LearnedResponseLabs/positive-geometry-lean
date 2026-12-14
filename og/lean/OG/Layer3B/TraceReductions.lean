/- SPDX-License-Identifier: Apache-2.0
   Trace reductions with explicit coefficient inputs; these are not completed frozen targets. -/
import OG.Layer3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open BigOperators MvPolynomial
namespace OG.Layer3

theorem support_power_exists (N e : ℕ) (b : SkewVar N →₀ ℕ)
    (hb : b ∈ ((S N)^e).support) :
    ∃ bs : Fin e → (SkewVar N →₀ ℕ), (∀ t, bs t ∈ (S N).support) ∧ b = ∑ t, bs t := by
  have hp : (∏ _t : Fin e, S N) = (S N)^e := by simp
  rw [← hp] at hb
  obtain ⟨bs,hbs,he⟩ := support_product_exists Finset.univ (fun _t : Fin e => S N) b hb
  exact ⟨bs,fun t => hbs t (Finset.mem_univ t),he⟩

theorem trace_of_single_congruence (N p : ℕ) (hp : 1 < p)
    (f : MvPolynomial (SkewVar N) (ZMod p))
    (honly : ∀ b ∈ f.support, (∀ i, b i % p = p-1) → b = (p-1) • ones N) :
    frobTrace p f = C (f.coeff ((p-1) • ones N)) := by
  classical
  have hc : ∀ i : SkewVar N, ((p-1) • ones N) i % p = p-1 := by
    intro i
    simp only [Finsupp.smul_apply,smul_eq_mul,ones_apply,mul_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hd : Finsupp.mapRange (fun v => v/p) (Nat.zero_div p) ((p-1) • ones N) = 0 := by
    ext i
    simp only [Finsupp.mapRange_apply,Finsupp.smul_apply,smul_eq_mul,ones_apply,mul_one,Finsupp.zero_apply]
    exact Nat.div_eq_of_lt (by omega)
  unfold frobTrace
  rw [Finset.sum_eq_single ((p-1) • ones N)]
  · rw [if_pos hc,hd]
    rfl
  · intro b hb hne
    split_ifs with h
    · exact False.elim (hne (honly b hb h))
    · rfl
  · intro hn
    have hz : f.coeff ((p-1) • ones N) = 0 := notMem_support_iff.mp hn
    simp [hz]

theorem chart_splitting_of_power_coefficient (N p : ℕ) [Fact p.Prime]
    (hN : 2 ≤ N) (hp : p ≠ 2)
    (hcoeff : ((S N)^(p-1)).coeff ((p-1) • ones N) = 2^(N.choose 2*(p-1))) :
    frobTrace p (sModP N p ^ (p-1)) = 1 := by
  classical
  have hpP : p.Prime := Fact.out
  have hpl : 3 ≤ p := by have := hpP.two_le; omega
  have hodd : p%2=1 := by obtain ⟨k,hk⟩ := hpP.odd_of_ne_two hp; omega
  have ht : frobTrace p (sModP N p ^ (p-1)) =
      C ((sModP N p ^ (p-1)).coeff ((p-1) • ones N)) := by
    apply trace_of_single_congruence N p (by omega)
    intro b hb hc
    have hbZ : b ∈ ((S N)^(p-1)).support := by
      apply support_map_subset (Int.castRingHom (ZMod p)) ((S N)^(p-1))
      simpa only [sModP,map_pow] using hb
    obtain ⟨bs,hbs,he⟩ := support_power_exists N (p-1) b hbZ
    rw [he]
    exact trace_vacuity N p hN hpl hodd bs hbs (by simpa only [← he] using hc)
  rw [ht]
  have hm : (sModP N p ^ (p-1)).coeff ((p-1) • ones N) =
      (2 : ZMod p) ^ (N.choose 2*(p-1)) := by
    unfold sModP
    rw [← map_pow,coeff_map,hcoeff]
    norm_num
  rw [hm]
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by omega : 0 < 2) hh
    omega
  have hfermat := ZMod.pow_card_sub_one_eq_one htwo
  rw [Nat.mul_comm (N.choose 2) (p-1),pow_mul,hfermat,one_pow,map_one]

theorem splitting_map_of_chart (N p : ℕ) [Fact p.Prime]
    (hchart : frobTrace p (sModP N p ^ (p-1)) = 1) :
    splittingMap N p 1 = 1 ∧
    (∀ f g, splittingMap N p (f+g) = splittingMap N p f + splittingMap N p g) ∧
    ∀ f g, splittingMap N p (f^p*g) = f * splittingMap N p g := by
  refine ⟨by simpa only [splittingMap,mul_one] using hchart,?_,?_⟩
  · intro f g
    simp only [splittingMap,mul_add,core_frobTrace_add]
  · intro f g
    unfold splittingMap
    rw [show sModP N p ^ (p-1) * (f^p*g) = f^p*(sModP N p ^ (p-1)*g) by ring,
      core_frobTrace_frobenius]

end OG.Layer3
