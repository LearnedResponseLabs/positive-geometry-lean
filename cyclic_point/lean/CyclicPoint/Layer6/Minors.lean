/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.MinorSquares
noncomputable section
open scoped BigOperators
namespace CyclicPoint.Layer6

lemma minor_sine_pos {n k : ℕ} (I : Bases n k) (a b : Fin k) (hab : a<b) :
    0 < Real.sin (Real.pi*((TP.index I b).val-(TP.index I a).val)/n) := by
  have hi := index_strictMono I hab
  have hn : (0 : ℝ)<n := by have := (TP.index I b).isLt; exact_mod_cast (show 0<n by omega)
  have hi' : ((TP.index I a).val : ℝ)<(TP.index I b).val := by exact_mod_cast hi
  have hb : ((TP.index I b).val : ℝ)<n := by exact_mod_cast (TP.index I b).isLt
  have ha : (0 : ℝ)≤(TP.index I a).val := Nat.cast_nonneg _
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hi')) hn
  · apply (div_lt_iff₀ hn).mpr
    nlinarith [Real.pi_pos]

lemma karpMinorValue_pos {n k : ℕ} (I : Bases n k) : 0 < karpMinorValue n k I := by
  apply mul_pos (pow_pos (by norm_num) _)
  apply Finset.prod_pos
  intro a _
  apply Finset.prod_pos
  intro b _
  split_ifs with h
  · exact minor_sine_pos I a b h
  · norm_num

/-- The squared complex Vandermonde identity determines the magnitude;
    strict-sign positivity fixes the orientation. -/
theorem karp_minor {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (I : Bases n k) :
    plucker (karp k n) I = karpMinorValue n k I := by
  have hm : k/2 ≤ k*(k-1)/2 := by
    by_cases h : k=1
    · subst k; norm_num
    · apply Nat.div_le_div_right
      have h2 : 2≤k := by omega
      have hsub : k-1+1=k := by omega
      nlinarith
  have hp : (4 : ℝ)^(k/2) * ((2 : ℝ)^(k*(k-1)/2-k/2))^2 = 4^(k*(k-1)/2) := by
    have he (d : ℕ) : ((2 : ℝ)^d)^2=(4 : ℝ)^d := by
      rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
      norm_num
    rw [he, ← pow_add, Nat.add_sub_of_le hm]
  have hs := minor_square_product I
  have hv : (4 : ℝ)^(k/2) * karpMinorValue n k I^2 =
      (4 : ℝ)^(k*(k-1)/2) *
        (∏ a : Fin k, ∏ b : Fin k, if a<b then
          Real.sin (Real.pi*((TP.index I b).val-(TP.index I a).val)/n) else 1)^2 := by
    unfold karpMinorValue
    rw [mul_pow, ← mul_assoc, hp]
  have he : plucker (karp k n) I^2 = karpMinorValue n k I^2 :=
    mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (4:ℝ)≠0)) (hs.trans hv.symm)
  have h1 := karp_positive hk hkn I
  have h2 := karpMinorValue_pos I
  nlinarith
end CyclicPoint.Layer6
