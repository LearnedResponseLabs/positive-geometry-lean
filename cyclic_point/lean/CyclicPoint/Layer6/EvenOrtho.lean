/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Inner
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma even_norm_data {n a : ℕ} (ha : a<n/2) :
    dotProduct (evenCos n a) (evenSin n a) = 0 ∧
    dotProduct (evenCos n a) (evenCos n a) = (n : ℝ)/2 ∧
    dotProduct (evenSin n a) (evenSin n a) = (n : ℝ)/2 := by
  have hm := even_modes (by omega : 2*a+1≤n)
  have hs : (signMatrix n).transpose = -signMatrix n := Layer1.signSkew n
  have hi := pair_inner _ hs _ _ _ ((evenPairs_order n).1 a ha).ne' hm.1 hm.2
  exact ⟨hi.1, trig_pair_norm _ hi.2⟩

lemma even_col_gram {n : ℕ} (c : Fin n) :
    (gram (signMatrix n)).mulVec (fun j => evenFourier n j c) =
      evenPairs n (c.val/2)^2 • (fun j => evenFourier n j c) := by
  have he : 2*(c.val/2)+1≤n := by have := c.isLt; omega
  have hm := even_modes he
  have hg := pair_gram _ (Layer1.signSkew n) _ _ _ hm.1 hm.2
  by_cases hl : n%2=1 ∧ c.val+1=n
  · rw [evenFourier_zero c hl.1 hl.2, Matrix.mulVec_smul, hg.1]
    simp [smul_smul, mul_comm]
  · by_cases hc : c.val%2=0
    · rw [evenFourier_cos c hc hl, Matrix.mulVec_smul, hg.1]
      simp [smul_smul, mul_comm]
    · rw [evenFourier_sin c (by omega), Matrix.mulVec_smul, hg.2]
      simp [smul_smul, mul_comm]

lemma even_col_norm {n : ℕ} (c : Fin n) :
    dotProduct (fun j => evenFourier n j c) (fun j => evenFourier n j c) = 1 := by
  have hn : 0<n := by have := c.isLt; omega
  by_cases hl : n%2=1 ∧ c.val+1=n
  · rw [evenFourier_zero c hl.1 hl.2]
    have he : 2*(c.val/2)+1=n := by omega
    have hz : evenCos n (c.val/2) = fun j : Fin n => (-1 : ℝ)^j.val :=
      funext (even_zero_cos he)
    rw [hz]
    exact normalized_zero_norm hn
  · have ha : c.val/2<n/2 := by have := c.isLt; omega
    by_cases hc : c.val%2=0
    · rw [evenFourier_cos c hc hl]
      exact normalized_pair_norm hn _ (even_norm_data ha).2.1
    · rw [evenFourier_sin c (by omega)]
      exact normalized_pair_norm hn _ (even_norm_data ha).2.2

theorem evenFourier_orthonormal (n : ℕ) : Orthonormal (evenFourier n) := by
  apply orthonormal_from_pairs (evenFourier n) (gram (signMatrix n))
    (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])
    (fun a => evenPairs n a^2) even_col_gram even_col_norm
  · intro c e hc he
    have hcl : ¬ (n%2=1 ∧ c.val+1=n) := by have := e.isLt; omega
    have heo : e.val%2=1 := by omega
    have hed : e.val/2=c.val/2 := by omega
    have ha : c.val/2<n/2 := by have := e.isLt; omega
    rw [evenFourier_cos c hc hcl, evenFourier_sin e heo, hed,
      smul_dotProduct, dotProduct_smul, (even_norm_data ha).1]
    simp
  · intro c e hne
    have hc : 2*(c.val/2)+1≤n := by have := c.isLt; omega
    have he : 2*(e.val/2)+1≤n := by have := e.isLt; omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact (evenPairs_sq_lt h he).ne'
    · exact (evenPairs_sq_lt h hc).ne
end CyclicPoint.Layer6
