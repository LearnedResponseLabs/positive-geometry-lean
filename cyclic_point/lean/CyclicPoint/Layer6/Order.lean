/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer6

/-- Apache-2.0 port of the small sign lemma in the supplied CotCycle.lean.
The open interval domain and cosine/sine normalization are preserved. -/
lemma cot_pos {x : ℝ} (h0 : 0 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

lemma cot_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < Real.pi / 2) :
    Real.cot y < Real.cot x := by
  rw [← Real.tan_inv_eq_cot, ← Real.tan_inv_eq_cot]
  exact (inv_lt_inv₀ (Real.tan_pos_of_pos_of_lt_pi_div_two (hx.trans hxy) hy)
    (Real.tan_pos_of_pos_of_lt_pi_div_two hx (hxy.trans hy))).mpr
    (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.le hy hxy)

lemma even_angle_bounds {n a : ℕ} (ha : a < n / 2) :
    0 < (2 * (a : ℝ) + 1) * Real.pi / (2 * n) ∧
    (2 * (a : ℝ) + 1) * Real.pi / (2 * n) < Real.pi / 2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hab : 2 * (a : ℝ) + 1 < n := by exact_mod_cast (show 2*a+1 < n by omega)
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    nlinarith [mul_lt_mul_of_pos_right hab Real.pi_pos]

lemma odd_angle_bounds {n a : ℕ} (ha : a < (n-1) / 2) :
    0 < ((a : ℝ) + 1) * Real.pi / n ∧
    ((a : ℝ) + 1) * Real.pi / n < Real.pi / 2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hab : 2 * ((a : ℝ) + 1) < n := by exact_mod_cast (show 2*(a+1) < n by omega)
  constructor
  · positivity
  · apply (div_lt_iff₀ hn).mpr
    nlinarith [mul_lt_mul_of_pos_right hab Real.pi_pos]

theorem evenPairs_order (n : ℕ) :
    (∀ a, a < n / 2 → 0 < evenPairs n a) ∧
    ∀ a b, a < b → b < n / 2 → evenPairs n b < evenPairs n a := by
  refine ⟨fun a ha => cot_pos (even_angle_bounds ha).1 (even_angle_bounds ha).2, ?_⟩
  intro a b hab hb
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply cot_strict (even_angle_bounds (hab.trans hb)).1 _ (even_angle_bounds hb).2
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*(n : ℝ))).mpr
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  exact_mod_cast (show 2*a+1 < 2*b+1 by omega)

theorem oddPairs_order (n : ℕ) :
    (∀ a, a < (n-1) / 2 → 0 < oddPairs n a) ∧
    ∀ a b, a < b → b < (n-1) / 2 → oddPairs n b < oddPairs n a := by
  refine ⟨fun a ha => cot_pos (odd_angle_bounds ha).1 (odd_angle_bounds ha).2, ?_⟩
  intro a b hab hb
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply cot_strict (odd_angle_bounds (hab.trans hb)).1 _ (odd_angle_bounds hb).2
  apply (div_lt_div_iff_of_pos_right hn).mpr
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  exact_mod_cast (show a+1 < b+1 by omega)
lemma evenPairs_zero {n a : ℕ} (ha : 2*a+1=n) : evenPairs n a = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*(a : ℝ)+1=n := by exact_mod_cast ha
  unfold evenPairs
  rw [hr]
  have he : (n : ℝ)*Real.pi/(2*n) = Real.pi/2 := by field_simp
  rw [he, Real.cot_eq_cos_div_sin]
  simp
lemma oddPairs_zero {n a : ℕ} (ha : 2*(a+1)=n) : oddPairs n a = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*((a : ℝ)+1)=n := by exact_mod_cast ha
  unfold oddPairs
  have he : ((a : ℝ)+1)*Real.pi/n = Real.pi/2 := by
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*Real.pi) hr]
  rw [he, Real.cot_eq_cos_div_sin]
  simp
lemma evenPairs_sq_lt {n a b : ℕ} (hab : a<b) (hb : 2*b+1≤n) :
    evenPairs n b ^ 2 < evenPairs n a ^ 2 := by
  have ha : a<n/2 := by omega
  have hpa := (evenPairs_order n).1 a ha
  by_cases hbb : b<n/2
  · have hp := (evenPairs_order n).1 b hbb
    have hl := (evenPairs_order n).2 a b hab hbb
    nlinarith
  · rw [evenPairs_zero (by omega : 2*b+1=n)]
    nlinarith
lemma oddPairs_sq_lt {n a b : ℕ} (hab : a<b) (hb : 2*(b+1)≤n) :
    oddPairs n b ^ 2 < oddPairs n a ^ 2 := by
  have ha : a<(n-1)/2 := by omega
  have hpa := (oddPairs_order n).1 a ha
  by_cases hbb : b<(n-1)/2
  · have hp := (oddPairs_order n).1 b hbb
    have hl := (oddPairs_order n).2 a b hab hbb
    nlinarith
  · rw [oddPairs_zero (by omega : 2*(b+1)=n)]
    nlinarith
end CyclicPoint.Layer6
