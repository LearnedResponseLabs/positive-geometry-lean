/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Defs
import Mathlib.Data.Matrix.Block
noncomputable section
open scoped BigOperators Matrix
open CyclicPoint.Layer3
namespace CyclicPoint.Layer8

def pairSplit (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

def prependPair (s : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ := fun a => if a=0 then s else τ (a-1)

lemma pairBlock_split (n : ℕ) (s : ℝ) (τ : ℕ → ℝ) :
    (pairBlock (n+2) (prependPair s τ)).submatrix (pairSplit n) (pairSplit n) =
      Matrix.fromBlocks (!![0,s;-s,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (pairBlock n τ) := by
  classical
  have heven (a : ℕ) : Even (a+2) ↔ Even a := by
    constructor
    · rintro ⟨b,hb⟩; exact ⟨b-1,by omega⟩
    · rintro ⟨b,hb⟩; exact ⟨b+1,by omega⟩
  have hleft (i : Fin 2) : (pairSplit n (Sum.inl i)).val = i.val := rfl
  have hright (i : Fin n) : (pairSplit n (Sum.inr i)).val = i.val+2 := by
    simp [pairSplit, Nat.add_comm]
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => fin_cases a <;> fin_cases b <;> norm_num [Matrix.submatrix_apply, pairBlock, hleft, prependPair]
    | inr b =>
      have hne : ¬ (Even a.val ∧ a.val+1=b.val+2) := by
        rcases a with ⟨a,ha⟩
        intro ⟨⟨k,hk⟩,hab⟩
        dsimp at hk hab
        omega
      have hne' : ¬ (Even (b.val+2) ∧ b.val+2+1=a.val) := by have := a.isLt; omega
      simp only [Matrix.submatrix_apply, pairBlock, hleft, hright, if_neg hne, if_neg hne']
      rfl
  | inr a =>
    cases b with
    | inl b =>
      have hne : ¬ (Even (a.val+2) ∧ a.val+2+1=b.val) := by have := b.isLt; omega
      have hne' : ¬ (Even b.val ∧ b.val+1=a.val+2) := by
        rcases b with ⟨b,hb⟩
        intro ⟨⟨k,hk⟩,hab⟩
        dsimp at hk hab
        omega
      simp only [Matrix.submatrix_apply, pairBlock, hleft, hright, if_neg hne, if_neg hne']
      rfl
    | inr b =>
      have ha : (a.val+2)/2 = a.val/2+1 := by omega
      have hb : (b.val+2)/2 = b.val/2+1 := by omega
      have he : (a.val+2+1=b.val+2) ↔ a.val+1=b.val := by omega
      have hf : (b.val+2+1=a.val+2) ↔ b.val+1=a.val := by omega
      simp [Matrix.submatrix_apply, pairBlock, hright, heven, ha, hb, he, hf, prependPair]

end CyclicPoint.Layer8
