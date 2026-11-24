/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.OddModes
import CyclicPoint.Layer6.PairAlgebra
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma oddFourier_cos {n : ℕ} (c : Fin (n-1)) (hc : c.val%2=0)
    (hl : ¬ (n%2=0 ∧ c.val+2=n)) :
    (fun j => oddFourier n j c) = Real.sqrt (2/n) • oddCos n (c.val/2) := by
  funext j
  simp [oddFourier, hl, hc, oddCos_phase]
lemma oddFourier_sin {n : ℕ} (c : Fin (n-1)) (hc : c.val%2=1) :
    (fun j => oddFourier n j c) = Real.sqrt (2/n) • oddSin n (c.val/2) := by
  have hl : ¬ (n%2=0 ∧ c.val+2=n) := by omega
  funext j
  simp [oddFourier, hl, hc, oddSin_phase]
lemma oddFourier_zero {n : ℕ} (c : Fin (n-1)) (ho : n%2=0) (hl : c.val+2=n) :
    (fun j => oddFourier n j c) = (1/Real.sqrt n) • oddCos n (c.val/2) := by
  have he : 2*(c.val/2+1)=n := by omega
  funext j
  simp [oddFourier, ho, hl, odd_zero_cos he, div_eq_mul_inv, mul_comm]

theorem oddFourier_eigen (n : ℕ) :
    compressed (ones n) * oddFourier n = oddFourier n * pairBlock (n-1) (oddPairs n) := by
  ext j c
  change ((compressed (ones n)).mulVec (fun i => oddFourier n i c)) j = _
  by_cases hl : n%2=0 ∧ c.val+2=n
  · have hc : c.val%2=0 := by omega
    have he : 2*(c.val/2+1)=n := by omega
    have hz : oddSin n (c.val/2) = 0 := funext (fun i => odd_zero_sin he i)
    rw [oddFourier_zero c hl.1 hl.2, Matrix.mulVec_smul, (odd_modes he.le).2.2.1, hz]
    rw [pair_mul_last _ _ j c hc (by omega)]
    simp
  · by_cases hc : c.val%2=0
    · have hc' : c.val+1 < n-1 := by have := c.isLt; omega
      let b : Fin (n-1) := ⟨c.val+1,hc'⟩
      have hb : b.val%2=1 := by dsimp [b]; omega
      have hba : b.val/2=c.val/2 := by dsimp [b]; omega
      have he : 2*(c.val/2+1) ≤ n := by omega
      rw [oddFourier_cos c hc hl, Matrix.mulVec_smul, (odd_modes he).2.2.1,
        pair_mul_even _ _ j c hc hc']
      have hcol := congrFun (oddFourier_sin b hb) j
      change _ = -oddPairs n (c.val/2) * oddFourier n j b
      rw [hcol, hba]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · have hc' : c.val%2=1 := by omega
      let b : Fin (n-1) := ⟨c.val-1,by omega⟩
      have hb : b.val%2=0 := by dsimp [b]; omega
      have hba : b.val/2=c.val/2 := by dsimp [b]; omega
      have hbl : ¬ (n%2=0 ∧ b.val+2=n) := by have := c.isLt; dsimp [b]; omega
      have he : 2*(c.val/2+1) ≤ n := by have := c.isLt; omega
      rw [oddFourier_sin c hc', Matrix.mulVec_smul, (odd_modes he).2.2.2,
        pair_mul_odd _ _ j c hc']
      have hcol := congrFun (oddFourier_cos b hb hbl) j
      change _ = oddPairs n (c.val/2) * oddFourier n j b
      rw [hcol, hba]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
end CyclicPoint.Layer6
