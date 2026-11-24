/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer7
noncomputable section
open scoped BigOperators
open Polynomial CyclicPoint.Layer3 CyclicPoint.Layer7
namespace CyclicPoint.Layer7Controls

theorem fixture_2111 : rankTwoPoly (![2,1,1,1] : Fin 4 → ℝ) = X^2 - C 9 * X + C 2 := by
  classical
  have h2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}} := by decide
  have h4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0,1,2,3}} := by decide
  norm_num [rankTwoPoly, esymm, Finset.sum_range_succ, Finset.sum_insert, Finset.prod_insert, h2, h4]
  simp (disch := decide) only [Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton]
  norm_num [Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, map_ofNat]
  ring

theorem fixture_22111 : rankTwoPoly (![2,2,1,1,1] : Fin 5 → ℝ) = X^2 - C 19 * X + C 16 := by
  classical
  have h2 : (Finset.univ : Finset (Fin 5)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}} := by decide
  have h4 : (Finset.univ : Finset (Fin 5)).powersetCard 4 = {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}} := by decide
  norm_num [rankTwoPoly, esymm, Finset.sum_range_succ, Finset.sum_insert, Finset.prod_insert, h2, h4]
  simp (disch := decide) only [Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton]
  norm_num [Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, map_ofNat]
  ring

theorem dropped_signs_no_positive_root (t : ℝ) (ht : 0 < t) : t^2 + 9*t + 2 ≠ 0 := by
  nlinarith [sq_nonneg t]

theorem retained_zero_only_real_root (t : ℝ) : t^5 + 14*t^3 + 9*t = 0 ↔ t = 0 := by
  have hp : 0 < t^4 + 14*t^2 + 9 := by positivity
  have he : t^5 + 14*t^3 + 9*t = t*(t^4 + 14*t^2 + 9) := by ring
  rw [he, mul_eq_zero]
  simp [ne_of_gt hp]

theorem odd_true_value_positive : 0 < (7 : ℝ) + 2*Real.sqrt 10 := by positivity

theorem optional_O1_empty_counterexample :
    (compressed (fun _ : Fin 0 => (1 : ℝ))).charpoly ≠
      oddCharpoly (squaredWeights (fun _ : Fin 0 => (1 : ℝ))) := by
  norm_num [oddCharpoly, Finset.sum_range_succ]

end CyclicPoint.Layer7Controls
