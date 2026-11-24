/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Waves
import CyclicPoint.Layer6.Order
import CyclicPoint.Layer6.Frames
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

def evenCos (n a : ℕ) : Fin n → ℝ := fun j =>
  Real.cos ((j.val : ℝ)*(2*((2*(a : ℝ)+1)*Real.pi/(2*n))))
def evenSin (n a : ℕ) : Fin n → ℝ := fun j =>
  Real.sin ((j.val : ℝ)*(2*((2*(a : ℝ)+1)*Real.pi/(2*n))))

lemma even_modes {n a : ℕ} (ha : 2*a+1 ≤ n) :
    (signMatrix n).mulVec (evenCos n a) = -evenPairs n a • evenSin n a ∧
    (signMatrix n).mulVec (evenSin n a) = evenPairs n a • evenCos n a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have har : 2*(a : ℝ)+1 ≤ n := by exact_mod_cast ha
  have h0 : 0 < (2*(a : ℝ)+1)*Real.pi/(2*n) := by positivity
  have hp : (2*(a : ℝ)+1)*Real.pi/(2*n) < Real.pi := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_right har Real.pi_pos.le, mul_pos hn Real.pi_pos]
  apply sign_negacyclic _ h0 hp
  have he : (n : ℝ)*(2*((2*(a : ℝ)+1)*Real.pi/(2*n))) = ((2*a+1 : ℕ) : ℝ)*Real.pi := by
    push_cast
    field_simp
    <;> ring
  rw [he, wave_pi]
  simp [pow_add, pow_mul]

lemma evenCos_phase (n a : ℕ) (j : Fin n) :
    evenCos n a j = Real.cos (((a : ℝ)+1/2)*(2*Real.pi*j.val/n)) := by
  unfold evenCos
  congr 1
  ring
lemma evenSin_phase (n a : ℕ) (j : Fin n) :
    evenSin n a j = Real.sin (((a : ℝ)+1/2)*(2*Real.pi*j.val/n)) := by
  unfold evenSin
  congr 1
  ring

lemma even_zero_cos {n a : ℕ} (ha : 2*a+1 = n) (j : Fin n) :
    evenCos n a j = (-1 : ℝ)^j.val := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*(a : ℝ)+1 = n := by exact_mod_cast ha
  unfold evenCos
  rw [hr]
  have he : (j.val : ℝ)*(2*((n : ℝ)*Real.pi/(2*n))) = (j.val : ℝ)*Real.pi := by
    field_simp
    <;> ring
  rw [he, Real.cos_nat_mul_pi]
lemma even_zero_sin {n a : ℕ} (ha : 2*a+1 = n) (j : Fin n) :
    evenSin n a j = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : 2*(a : ℝ)+1 = n := by exact_mod_cast ha
  unfold evenSin
  rw [hr]
  have he : (j.val : ℝ)*(2*((n : ℝ)*Real.pi/(2*n))) = (j.val : ℝ)*Real.pi := by
    field_simp
    <;> ring
  rw [he, Real.sin_nat_mul_pi]
end CyclicPoint.Layer6
