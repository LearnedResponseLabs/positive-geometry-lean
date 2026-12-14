/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3B.Score
import OG.Layer3B.TraceReductions
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators MvPolynomial
namespace OG.Layer3

theorem core_newton_power_coefficient_b (N : ℕ) (hN : 2 ≤ N) (e : ℕ) (he : 1 ≤ e) :
    ((S N) ^ e).coeff (e • ones N) = ((S N).coeff (ones N)) ^ e ∧
    (Even e → ((S N) ^ e).coeff (e • ones N) = 2 ^ (N.choose 2 * e)) := by
  have hc : ((S N)^e).coeff (e • ones N)=((S N).coeff (ones N))^e := by
    have hh := coeff_product_unique (fun _t : Fin e => S N) (fun _t : Fin e => ones N)
      (fun _ => ones_in_support N hN) (by
        intro bs hbs hs
        funext i
        apply power_tuple_unique N e hN bs hbs
        simpa using hs)
    simpa using hh
  refine ⟨hc,?_⟩
  intro heven
  rw [hc]
  rcases core_newton_coefficient_b N hN with hs|hs
  · rw [hs,← pow_mul]
  · rw [hs,heven.neg_pow,← pow_mul]

theorem core_chart_splitting_b (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    frobTrace p (sModP N p ^ (p - 1)) = 1 := by
  apply chart_splitting_of_power_coefficient N p hN hp
  have hprime : p.Prime := Fact.out
  exact (core_newton_power_coefficient_b N hN (p-1) (by have := hprime.two_le;omega)).2 (hprime.even_sub_one hp)

theorem core_splitting_map_b (N p : ℕ) [Fact p.Prime] (hN : 2 ≤ N) (hp : p ≠ 2) :
    splittingMap N p 1 = 1 ∧
    (∀ f g, splittingMap N p (f + g) = splittingMap N p f + splittingMap N p g) ∧
    ∀ f g, splittingMap N p (f ^ p * g) = f * splittingMap N p g := by
  exact splitting_map_of_chart N p (core_chart_splitting_b N p hN hp)

end OG.Layer3
