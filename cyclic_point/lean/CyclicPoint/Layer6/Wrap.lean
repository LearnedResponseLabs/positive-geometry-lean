/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Signed
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3 CyclicPoint.Layer5
namespace CyclicPoint.Layer6

lemma cyclicValue_pos {n k : ℕ} (hk : 1≤k) (hkn : k≤n) : 0<cyclicValue k n := by
  unfold cyclicValue
  split_ifs with hp
  · apply Finset.prod_pos
    intro a ha
    exact sq_pos_of_pos ((evenPairs_order n).1 a (by have := Finset.mem_range.mp ha; omega))
  · apply mul_pos (by exact_mod_cast (show 0<n by omega))
    apply Finset.prod_pos
    intro a ha
    exact sq_pos_of_pos ((oddPairs_order n).1 a (by have := Finset.mem_range.mp ha; omega))

lemma shift_vecMul {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) :
    v ᵥ* twistedShift X = shiftLinear n k (v ᵥ* X) := by
  ext j
  simp [Matrix.vecMul, dotProduct, twistedShift, shiftLinear, Finset.mul_sum, mul_left_comm]

lemma shift_fullRank {n k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (hX : FullRowRank X) :
    FullRowRank (twistedShift X) := by
  intro u v huv
  apply hX
  apply shiftLinear_injective n k
  change shiftLinear n k (u ᵥ* X) = shiftLinear n k (v ᵥ* X)
  rw [← shift_vecMul, ← shift_vecMul]
  exact huv

/-- Uniqueness supplies the row change; preservation of the signed minor sum fixes its determinant. -/
theorem karp_twistedShift {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ, R.det = 1 ∧ twistedShift (karp k n) = R * karp k n := by
  have hK := karp_fullRank hk hkn
  have hS := shift_fullRank _ hK
  have hplane := (flagship_equality hk hkn _ hS).mp (by rw [part_twistedShift, karp_part hk hkn])
  obtain ⟨R,hR,he⟩ := (samePlane_iff_rowChange _ _ hS hK).mp hplane
  refine ⟨R,?_,he⟩
  have hn : PG.total (bases n k) (TP.maxMinor (karp k n)) ≠ 0 := by
    intro hz
    have hp := cyclicValue_pos hk hkn
    rw [← karp_part hk hkn, part, PG.participation, hz] at hp
    norm_num at hp
  have ht : PG.total (bases n k) (TP.maxMinor (twistedShift (karp k n))) =
      PG.total (bases n k) (TP.maxMinor (karp k n)) := by
    unfold PG.total
    simp_rw [maxMinor_twShift]
    exact sum_rotate _
  rw [he] at ht
  unfold PG.total at ht hn
  simp_rw [maxMinor_rowChange] at ht
  rw [← Finset.mul_sum] at ht
  apply (mul_right_cancel₀ hn)
  simpa using ht
end CyclicPoint.Layer6
