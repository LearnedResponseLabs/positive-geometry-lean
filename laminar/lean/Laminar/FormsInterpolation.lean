/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsCramer
noncomputable section
open scoped Matrix
open Finset
namespace Laminar
variable {k : ℕ}

lemma forms_lagrange (t : Fin (k + 1) → ℝ) (ht : Function.Injective t) :
    ∑ i, t i ^ k / ∏ j ∈ Finset.univ.erase i, (t i - t j) = 1 := by
  have hp : (Polynomial.X ^ k : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    simp only [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self k
  simpa using (Lagrange.coeff_eq_sum (s := Finset.univ) (v := t) ht.injOn hp).symm

lemma forms_stellar_scalar (u v : Fin (k + 1) → ℝ) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j, i ≠ j → u i * v j - u j * v i ≠ 0) :
    1 / ∏ i, v i = ∑ i, u i ^ k / (v i * ∏ j ∈ Finset.univ.erase i, (u i * v j - u j * v i)) := by
  let t : Fin (k + 1) → ℝ := fun i => u i / v i
  have ht : Function.Injective t := by
    intro i j hij
    by_contra hn
    apply huv i j hn
    have he : u i * v j = u j * v i := (div_eq_div_iff (hv i) (hv j)).mp hij
    exact sub_eq_zero.mpr he
  have hprod (i) :
      v i * ∏ j ∈ Finset.univ.erase i, (u i * v j - u j * v i) =
        v i ^ k * (∏ j, v j) * ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
    have he (j) : u i * v j - u j * v i = v i * v j * (t i - t j) := by
      dsimp [t]; field_simp [hv i, hv j]
    simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const]
    have hc : (Finset.univ.erase i).card = k := by simp
    rw [hc, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
    ring
  have hterm (i) :
      u i ^ k / (v i * ∏ j ∈ Finset.univ.erase i, (u i * v j - u j * v i)) =
        (1 / ∏ j, v j) * (t i ^ k / ∏ j ∈ Finset.univ.erase i, (t i - t j)) := by
    rw [hprod]
    dsimp [t]
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, forms_lagrange t ht, mul_one]
end Laminar
