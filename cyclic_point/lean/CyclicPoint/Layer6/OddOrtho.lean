/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Inner
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma odd_norm_data {n a : ℕ} (ha : a<(n-1)/2) :
    dotProduct (oddCos n a) (oddSin n a) = 0 ∧
    dotProduct (oddCos n a) (oddCos n a) = (n : ℝ)/2 ∧
    dotProduct (oddSin n a) (oddSin n a) = (n : ℝ)/2 := by
  have hm := odd_modes (by omega : 2*(a+1)≤n)
  have hs : (compressed (ones n)).transpose = -compressed (ones n) := compressed_skew (ones n)
  have hi := pair_inner _ hs _ _ _ ((oddPairs_order n).1 a ha).ne' hm.2.2.1 hm.2.2.2
  exact ⟨hi.1, trig_pair_norm _ hi.2⟩

lemma odd_col_gram {n : ℕ} (c : Fin (n-1)) :
    (gram (compressed (ones n))).mulVec (fun j => oddFourier n j c) =
      oddPairs n (c.val/2)^2 • (fun j => oddFourier n j c) := by
  have he : 2*(c.val/2+1)≤n := by have := c.isLt; omega
  have hm := odd_modes he
  have hg := pair_gram _ (compressed_skew (ones n)) _ _ _ hm.2.2.1 hm.2.2.2
  by_cases hl : n%2=0 ∧ c.val+2=n
  · rw [oddFourier_zero c hl.1 hl.2, Matrix.mulVec_smul, hg.1]
    simp [smul_smul, mul_comm]
  · by_cases hc : c.val%2=0
    · rw [oddFourier_cos c hc hl, Matrix.mulVec_smul, hg.1]
      simp [smul_smul, mul_comm]
    · rw [oddFourier_sin c (by omega), Matrix.mulVec_smul, hg.2]
      simp [smul_smul, mul_comm]

lemma odd_col_norm {n : ℕ} (c : Fin (n-1)) :
    dotProduct (fun j => oddFourier n j c) (fun j => oddFourier n j c) = 1 := by
  have hn : 0<n := by have := c.isLt; omega
  by_cases hl : n%2=0 ∧ c.val+2=n
  · rw [oddFourier_zero c hl.1 hl.2]
    have he : 2*(c.val/2+1)=n := by omega
    have hz : oddCos n (c.val/2) = fun j : Fin n => (-1 : ℝ)^j.val :=
      funext (odd_zero_cos he)
    rw [hz]
    exact normalized_zero_norm hn
  · have ha : c.val/2<(n-1)/2 := by have := c.isLt; omega
    by_cases hc : c.val%2=0
    · rw [oddFourier_cos c hc hl]
      exact normalized_pair_norm hn _ (odd_norm_data ha).2.1
    · rw [oddFourier_sin c (by omega)]
      exact normalized_pair_norm hn _ (odd_norm_data ha).2.2

theorem oddFourier_orthonormal (n : ℕ) : Orthonormal (oddFourier n) := by
  apply orthonormal_from_pairs (oddFourier n) (gram (compressed (ones n)))
    (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
    (fun a => oddPairs n a^2) odd_col_gram odd_col_norm
  · intro c e hc he
    have hcl : ¬ (n%2=0 ∧ c.val+2=n) := by have := e.isLt; omega
    have heo : e.val%2=1 := by omega
    have hed : e.val/2=c.val/2 := by omega
    have ha : c.val/2<(n-1)/2 := by have := e.isLt; omega
    rw [oddFourier_cos c hc hcl, oddFourier_sin e heo, hed,
      smul_dotProduct, dotProduct_smul, (odd_norm_data ha).1]
    simp
  · intro c e hne
    have hc : 2*(c.val/2+1)≤n := by have := c.isLt; omega
    have he : 2*(e.val/2+1)≤n := by have := e.isLt; omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact (oddPairs_sq_lt h he).ne'
    · exact (oddPairs_sq_lt h hc).ne
lemma oddFourier_perp (n : ℕ) : columnsPerp (ones n) (oddFourier n) := by
  intro c
  have he : 2*(c.val/2+1)≤n := by have := c.isLt; omega
  have hm := odd_modes he
  change ∑ j, ones n j * oddFourier n j c = 0
  simp only [ones, one_mul]
  by_cases hl : n%2=0 ∧ c.val+2=n
  · have hh := congrArg (fun v : Fin n → ℝ => ∑ j, v j) (oddFourier_zero c hl.1 hl.2)
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hm.1, mul_zero] using hh
  · by_cases hc : c.val%2=0
    · have hh := congrArg (fun v : Fin n → ℝ => ∑ j, v j) (oddFourier_cos c hc hl)
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hm.1, mul_zero] using hh
    · have hh := congrArg (fun v : Fin n → ℝ => ∑ j, v j) (oddFourier_sin c (by omega))
      simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hm.2.1, mul_zero] using hh

theorem oddFourier_frame (n : ℕ) (hn : 1 ≤ n) :
    Orthonormal (lineFrame (ones n) (oddFourier n)) ∧ columnsPerp (ones n) (oddFourier n) := by
  have hg : ones n ≠ 0 := by
    intro he
    have hh := congrFun he ⟨0,by omega⟩
    simpa [ones] using hh
  exact ⟨lineFrame_orthonormal (ones n) hg (oddFourier n)
    (oddFourier_orthonormal n) (oddFourier_perp n), oddFourier_perp n⟩
end CyclicPoint.Layer6
