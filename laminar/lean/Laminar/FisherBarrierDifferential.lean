/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FisherBarrier

noncomputable section
open scoped Matrix
open Finset
namespace Laminar

/-- The actual barrier differential, used to make the swapped-weight control analytic. -/
lemma fisher_barrier_fderiv (a : Fin 4 → Fin 3 → ℝ) (b w : Fin 4 → ℝ)
    (x u : Fin 3 → ℝ) (hx : ∀ i, slack a b i x ≠ 0) :
    fderiv ℝ (barrier a b w) x u = ∑ i, w i * (a i ⬝ᵥ u) / slack a b i x := by
  have hd (i : Fin 4) : HasFDerivAt (fun z : Fin 3 → ℝ => ∑ j, a i j * z j)
      (∑ j, a i j • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum (fun j _ => (hasFDerivAt_apply j x).const_mul (a i j))
  have hl (i : Fin 4) := (((hd i).const_sub (b i)).log (hx i)).const_mul (w i)
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hl i)).neg
  change fderiv ℝ (-fun z : Fin 3 → ℝ => ∑ i, w i * Real.log (b i - ∑ j, a i j * z j)) x u = _
  rw [h.fderiv]
  simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(w i * ((slack a b i x)⁻¹ * (-(∑ j, a i j * u j)))) = _
  simp only [dotProduct]
  ring

end Laminar
