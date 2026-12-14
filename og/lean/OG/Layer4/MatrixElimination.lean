/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer4Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
noncomputable section
open BigOperators
namespace OG.L4

lemma det_upper_rank {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (rank : I → ℕ) (hr : Function.Injective rank)
    (hz : ∀ i j, rank j < rank i → M i j=0) : M.det=∏ i, M i i := by
  letI : LinearOrder I := LinearOrder.lift' rank hr
  apply Matrix.det_of_upperTriangular
  intro i j hij
  exact hz i j hij

lemma det_lower_rank {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (rank : I → ℕ) (hr : Function.Injective rank)
    (hz : ∀ i j, rank i < rank j → M i j=0) : M.det=∏ i, M i i := by
  rw [← Matrix.det_transpose]
  exact det_upper_rank M.transpose rank hr (fun i j h => hz j i h)

def rowChange {I : Type*} [DecidableEq I] (a : I → ℤ) (pred : I → I) : Matrix I I ℤ :=
  fun i j => (if i=j then 1 else 0)+(if pred i=j then a i else 0)

lemma rowChange_mul {I J : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (pred : I → I) (M : Matrix I J ℤ) (i : I) (j : J) :
    (rowChange a pred * M) i j = M i j+a i*M (pred i) j := by
  simp [rowChange,Matrix.mul_apply,add_mul,Finset.sum_add_distrib,ite_mul]

lemma det_rowChange {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (pred : I → I) (rank : I → ℕ) (hr : Function.Injective rank)
    (hprev : ∀ i, a i ≠ 0 → rank (pred i) < rank i) : (rowChange a pred).det=1 := by
  rw [det_lower_rank _ rank hr]
  · apply Finset.prod_eq_one
    intro i hi
    have hh : pred i=i → a i=0 := by
      intro h
      by_contra hn
      have := hprev i hn
      rw [h] at this
      omega
    simp only [rowChange,if_pos rfl]
    by_cases he : pred i=i <;> simp [he,hh]
  · intro i j hij
    have hne : i ≠ j := by intro he; subst j; omega
    simp only [rowChange,if_neg hne,zero_add]
    split_ifs with he
    · by_contra hn
      have := hprev i hn
      rw [he] at this
      omega
    · rfl

lemma det_rowChange_up {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (pred : I → I) (rank : I → ℕ) (hr : Function.Injective rank)
    (hprev : ∀ i, a i ≠ 0 → rank i < rank (pred i)) : (rowChange a pred).det=1 := by
  rw [det_upper_rank _ rank hr]
  · apply Finset.prod_eq_one
    intro i hi
    have hh : pred i=i → a i=0 := by
      intro h
      by_contra hn
      have := hprev i hn
      rw [h] at this
      omega
    simp only [rowChange,if_pos rfl]
    by_cases he : pred i=i <;> simp [he,hh]
  · intro i j hij
    have hne : i ≠ j := by intro he; subst j; omega
    simp only [rowChange,if_neg hne,zero_add]
    split_ifs with he
    · by_contra hn
      have := hprev i hn
      rw [he] at this
      omega
    · rfl

lemma det_rowChange_mul {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (pred : I → I) (rank : I → ℕ) (hr : Function.Injective rank)
    (hprev : ∀ i, a i ≠ 0 → rank (pred i) < rank i) (M : Matrix I I ℤ) :
    (rowChange a pred * M).det=M.det := by rw [Matrix.det_mul,det_rowChange a pred rank hr hprev,one_mul]

end OG.L4
