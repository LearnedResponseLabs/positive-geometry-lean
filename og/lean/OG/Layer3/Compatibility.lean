/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.Trace
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open BigOperators MvPolynomial
namespace OG.Layer3

theorem reduced_product (N p : ℕ) : sModP N p = ∏ j : Fin N, facetModP N p j := by
  simp only [sModP,S,facetModP,map_prod]

theorem core_facets_compatible (N p : ℕ) [Fact p.Prime] (j : Fin N)
    (g : MvPolynomial (SkewVar N) (ZMod p)) :
    facetModP N p j ∣ splittingMap N p (facetModP N p j * g) := by
  classical
  have hdiv : facetModP N p j ∣ sModP N p := by
    rw [reduced_product]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨t,ht⟩ := hdiv
  have hp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hpow : facetModP N p j^(p-1)*facetModP N p j=facetModP N p j^p := by
    rw [← pow_succ,hp]
  have he : (facetModP N p j*t)^(p-1)*(facetModP N p j*g) =
      facetModP N p j^p*(t^(p-1)*g) := by
    rw [mul_pow,← hpow]
    ring
  refine ⟨frobTrace p (t^(p-1)*g),?_⟩
  unfold splittingMap
  rw [ht,he,core_frobTrace_frobenius]

end OG.Layer3
