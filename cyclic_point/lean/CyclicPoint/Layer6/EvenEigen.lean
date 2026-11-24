/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Modes
import CyclicPoint.Layer6.PairAlgebra
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma evenFourier_cos {n : ℕ} (c : Fin n) (hc : c.val%2=0)
    (hl : ¬ (n%2=1 ∧ c.val+1=n)) :
    (fun j => evenFourier n j c) = Real.sqrt (2/n) • evenCos n (c.val/2) := by
  funext j
  simp [evenFourier, hl, hc, evenCos_phase]
lemma evenFourier_sin {n : ℕ} (c : Fin n) (hc : c.val%2=1) :
    (fun j => evenFourier n j c) = Real.sqrt (2/n) • evenSin n (c.val/2) := by
  have hl : ¬ (n%2=1 ∧ c.val+1=n) := by omega
  funext j
  simp [evenFourier, hl, hc, evenSin_phase]
lemma evenFourier_zero {n : ℕ} (c : Fin n) (ho : n%2=1) (hl : c.val+1=n) :
    (fun j => evenFourier n j c) = (1/Real.sqrt n) • evenCos n (c.val/2) := by
  have he : 2*(c.val/2)+1=n := by omega
  funext j
  simp [evenFourier, ho, hl, even_zero_cos he, div_eq_mul_inv, mul_comm]

theorem evenFourier_eigen (n : ℕ) :
    weightedSign (ones n) * evenFourier n = evenFourier n * pairBlock n (evenPairs n) := by
  rw [weightedSign_ones]
  ext j c
  change ((signMatrix n).mulVec (fun i => evenFourier n i c)) j = _
  by_cases hl : n%2=1 ∧ c.val+1=n
  · have hc : c.val%2=0 := by omega
    have he : 2*(c.val/2)+1=n := by omega
    have hz : evenSin n (c.val/2) = 0 := funext (fun i => even_zero_sin he i)
    rw [evenFourier_zero c hl.1 hl.2, Matrix.mulVec_smul, (even_modes he.le).1, hz]
    rw [pair_mul_last _ _ j c hc hl.2]
    simp
  · by_cases hc : c.val%2=0
    · have hc' : c.val+1 < n := by have := c.isLt; omega
      let b : Fin n := ⟨c.val+1,hc'⟩
      have hb : b.val%2=1 := by dsimp [b]; omega
      have hba : b.val/2=c.val/2 := by dsimp [b]; omega
      have he : 2*(c.val/2)+1 ≤ n := by omega
      rw [evenFourier_cos c hc hl, Matrix.mulVec_smul, (even_modes he).1,
        pair_mul_even _ _ j c hc hc']
      have hcol := congrFun (evenFourier_sin b hb) j
      change _ = -evenPairs n (c.val/2) * evenFourier n j b
      rw [hcol, hba]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · have hc' : c.val%2=1 := by omega
      let b : Fin n := ⟨c.val-1,by omega⟩
      have hb : b.val%2=0 := by dsimp [b]; omega
      have hba : b.val/2=c.val/2 := by dsimp [b]; omega
      have hbl : ¬ (n%2=1 ∧ b.val+1=n) := by have := c.isLt; dsimp [b]; omega
      have he : 2*(c.val/2)+1 ≤ n := by have := c.isLt; omega
      rw [evenFourier_sin c hc', Matrix.mulVec_smul, (even_modes he).2,
        pair_mul_odd _ _ j c hc']
      have hcol := congrFun (evenFourier_cos b hb hbl) j
      change _ = evenPairs n (c.val/2) * evenFourier n j b
      rw [hcol, hba]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
end CyclicPoint.Layer6
