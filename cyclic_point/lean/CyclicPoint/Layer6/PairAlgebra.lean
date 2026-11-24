/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer6.Defs
noncomputable section
open scoped BigOperators
open CyclicPoint.Layer3
namespace CyclicPoint.Layer6

lemma pair_mul_even {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (σ : ℕ → ℝ)
    (j : Fin n) (c : Fin d) (hc : c.val % 2 = 0) (hlt : c.val+1 < d) :
    (U * pairBlock d σ) j c = -σ (c.val/2) * U j ⟨c.val+1,hlt⟩ := by
  classical
  let b : Fin d := ⟨c.val+1,hlt⟩
  have he : Even c.val := ⟨c.val/2,by omega⟩
  have hb : ¬ Even b.val := by rintro ⟨a,ha⟩; dsimp [b] at ha; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [pairBlock, he, hb, b, mul_comm]
  · intro a _ hab
    have h1 : ¬ (Even a.val ∧ a.val+1 = c.val) := by rintro ⟨⟨v,hv⟩,hv'⟩; omega
    have h2 : ¬ (Even c.val ∧ c.val+1 = a.val) := by
      rintro ⟨_,hv⟩
      apply hab
      apply Fin.ext
      exact hv.symm
    simp [pairBlock, h1, h2]
  · simp

lemma pair_mul_odd {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (σ : ℕ → ℝ)
    (j : Fin n) (c : Fin d) (hc : c.val % 2 = 1) :
    (U * pairBlock d σ) j c = σ (c.val/2) * U j ⟨c.val-1,by omega⟩ := by
  classical
  let b : Fin d := ⟨c.val-1,by omega⟩
  have he : ¬ Even c.val := by rintro ⟨a,ha⟩; omega
  have hb : Even b.val := ⟨b.val/2,by dsimp [b]; omega⟩
  have hbc : b.val+1 = c.val := by dsimp [b]; omega
  have hd : b.val/2 = c.val/2 := by dsimp [b]; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [pairBlock, hb, hbc, hd]
    exact mul_comm _ _
  · intro a _ hab
    have h1 : ¬ (Even a.val ∧ a.val+1 = c.val) := by
      rintro ⟨_,hv⟩
      apply hab
      apply Fin.ext
      dsimp [b]
      omega
    simp [pairBlock, h1, he]
  · simp

lemma pair_mul_last {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℝ) (σ : ℕ → ℝ)
    (j : Fin n) (c : Fin d) (hc : c.val % 2 = 0) (hl : c.val+1 = d) :
    (U * pairBlock d σ) j c = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  have h1 : ¬ (Even a.val ∧ a.val+1 = c.val) := by rintro ⟨⟨v,hv⟩,hv'⟩; omega
  have h2 : ¬ (Even c.val ∧ c.val+1 = a.val) := by have := a.isLt; omega
  simp [pairBlock, h1, h2]
end CyclicPoint.Layer6
