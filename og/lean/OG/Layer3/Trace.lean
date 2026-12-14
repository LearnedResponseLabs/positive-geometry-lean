/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
open BigOperators MvPolynomial
namespace OG.Layer3

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem trace_eq_sum (p : ℕ) (f : MvPolynomial σ (ZMod p)) :
    frobTrace p f = Finsupp.sum (AddMonoidAlgebra.coeff f) (fun b c => if ∀ i, b i % p = p-1 then
      monomial (Finsupp.mapRange (fun v => v/p) (Nat.zero_div p) b) c else 0) := rfl

theorem core_frobTrace_add (p : ℕ) (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f+g) = frobTrace p f + frobTrace p g := by
  classical
  simp only [trace_eq_sum]
  apply Finsupp.sum_add_index'
  · intro b
    split_ifs <;> simp
  · intro b c d
    split_ifs <;> simp [map_add]

theorem trace_monomial (p : ℕ) (b : σ →₀ ℕ) (c : ZMod p) :
    frobTrace p (monomial b c) = if ∀ i, b i % p = p-1 then
      monomial (Finsupp.mapRange (fun v => v/p) (Nat.zero_div p) b) c else 0 := by
  classical
  rw [trace_eq_sum]
  apply MvPolynomial.sum_monomial_eq
  split_ifs <;> simp

theorem trace_monomial_frobenius (p : ℕ) [Fact p.Prime]
    (a b : σ →₀ ℕ) (c d : ZMod p) :
    frobTrace p (monomial a c ^ p * monomial b d) =
      monomial a c * frobTrace p (monomial b d) := by
  classical
  have hp : 0<p := (Fact.out : p.Prime).pos
  rw [monomial_pow,monomial_mul,ZMod.pow_card,trace_monomial,trace_monomial]
  have hcong : (∀ i, (p • a+b) i % p=p-1) ↔ ∀ i,b i%p=p-1 := by
    simp [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.add_mod]
  simp only [hcong]
  split_ifs with h
  · rw [monomial_mul]
    apply congrArg (fun t : σ →₀ ℕ => monomial t (c*d))
    ext i
    simp only [Finsupp.mapRange_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rw [Nat.mul_add_div hp]
  · simp

theorem core_frobTrace_frobenius (p : ℕ) [Fact p.Prime]
    (f g : MvPolynomial σ (ZMod p)) :
    frobTrace p (f ^ p * g) = f * frobTrace p g := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | monomial b d => exact trace_monomial_frobenius p a b c d
    | add g h hg hh => simp only [mul_add,core_frobTrace_add,hg,hh]
  | add f h hf hh =>
    rw [add_pow_char,add_mul,core_frobTrace_add,hf,hh,add_mul]

end OG.Layer3
