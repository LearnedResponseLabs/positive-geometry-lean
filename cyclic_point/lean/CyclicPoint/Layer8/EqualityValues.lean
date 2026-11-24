/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.WirtingerValue
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

lemma gap_selected_positive {n m : ℕ} (σ : ℕ → ℝ) (hm1 : 1≤m) (hm : 2*m≤n)
    (hs : ∀ a, a<n/2 → 0≤σ a) (ho : ∀ a b, a≤b → b<n/2 → σ b≤σ a)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1)) : ∀ j, j<m → 0<σ j := by
  have h0 : 0<σ (m-1) := by
    by_cases h : m<n/2
    · have := hs m h; simp only [if_pos h] at hg; linarith
    · simpa only [if_neg h] using hg
  intro j hj
  exact lt_of_lt_of_le h0 (ho j (m-1) (by omega) (by omega))

lemma positive_product_equality {m : ℕ} (σ τ : ℕ → ℝ)
    (hs : ∀ j, j<m → 0<σ j) (ht : ∀ j, j<m → 0≤τ j)
    (hle : ∀ j, j<m → τ j≤σ j)
    (heq : (∏ j ∈ Finset.range m, τ j)^2 = (∏ j ∈ Finset.range m, σ j)^2) :
    ∀ j, j<m → τ j=σ j := by
  have hp : 0<∏ j ∈ Finset.range m, σ j := Finset.prod_pos (fun j hj => hs j (Finset.mem_range.mp hj))
  have ht0 : 0≤∏ j ∈ Finset.range m, τ j := Finset.prod_nonneg (fun j hj => ht j (Finset.mem_range.mp hj))
  have he : (∏ j ∈ Finset.range m, τ j) = ∏ j ∈ Finset.range m, σ j := by nlinarith
  have htp : ∀ j, j<m → 0<τ j := by
    intro j hj
    have hn : τ j ≠ 0 := (Finset.prod_ne_zero_iff.mp (by rw [he]; exact hp.ne')) j (Finset.mem_range.mpr hj)
    exact lt_of_le_of_ne (ht j hj) hn.symm
  intro j hj
  apply le_antisymm (hle j hj)
  by_contra! h
  have hh := Finset.prod_lt_prod (fun a ha => htp a (Finset.mem_range.mp ha))
    (fun a ha => hle a (Finset.mem_range.mp ha)) ⟨j,Finset.mem_range.mpr hj,h⟩
  linarith

lemma attains_normalize {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (R : Matrix (Fin (2*m)) (Fin (2*m)) ℝ)
    (hQ : Orthonormal Q) (hR : R.det≠0) (ha : Attains (powerForm A m) c (R*Q.transpose)) :
    (formEval (powerForm A m) Q.transpose)^2=c^2 := by
  have h := ha.2
  rw [formEval_rowChange,gram_rowChange,mul_pow,Matrix.transpose_transpose,hQ,
    Matrix.det_one,mul_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hR)
  nlinarith [h]

lemma attaining_pair_values {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (U : Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → ℝ)
    (hU : SkewNormalForm A U σ) (hm1 : 1≤m) (hm : 2*m≤n)
    (hg : (if m<n/2 then σ m else 0)<σ (m-1))
    (Q : Matrix (Fin n) (Fin (2*m)) ℝ) (hQ : Orthonormal Q)
    (V : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (τ : ℕ → ℝ)
    (hV : SkewNormalForm (Q.transpose*A*Q) V τ)
    (ha : (formEval (powerForm A m) Q.transpose)^2=(∏ a ∈ Finset.range m, σ a)^2) :
    ∀ j, j<m → τ j=σ j := by
  apply positive_product_equality σ τ
    (gap_selected_positive σ hm1 hm hU.2.2.1 hU.2.2.2 hg)
    (fun j hj => hV.2.2.1 j (by simpa using hj))
    (compression_pair_bound A hA U σ hU hm Q hQ V τ hV)
  simpa only [powerForm_eval_sq A hA,Matrix.transpose_transpose,normal_det _ V τ hV] using ha

end CyclicPoint.Layer8
