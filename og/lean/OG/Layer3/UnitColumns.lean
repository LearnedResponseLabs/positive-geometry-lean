/- SPDX-License-Identifier: Apache-2.0
   Determinant bridges for the open minor expansion; no frozen target is asserted here. -/
import OG.Layer3.PairReduction
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.Layer3

theorem det_reindex_sign {R α β : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β β R) (r c : α ≃ β) :
    ∃ ε : ℤ,(ε=1 ∨ ε = -1) ∧ M.det=(ε:R)*(M.submatrix r c).det := by
  classical
  let s : Equiv.Perm α := c.trans r.symm
  have he : M.submatrix r c=(M.submatrix r r).submatrix id s := by
    ext i j
    simp [s,Matrix.submatrix_apply]
  have hdet : (M.submatrix r c).det=((s.sign : ℤ):R)*M.det := by
    rw [he,Matrix.det_permute',Matrix.det_submatrix_equiv_self]
  have hs : (s.sign : ℤ)=1 ∨ (s.sign : ℤ) = -1 := Int.isUnit_iff.mp s.sign.isUnit
  refine ⟨(s.sign : ℤ),hs,?_⟩
  rcases hs with hs|hs
  · simp only [hs,Int.cast_one,one_mul] at *
    exact hdet.symm
  · simp only [hs,Int.cast_one,Int.cast_neg,neg_mul,one_mul] at *
    linear_combination hdet

theorem unit_column_minor {R : Type*} [CommRing R] {N : ℕ}
    (A M : Matrix (Fin N) (Fin N) R) (rows cols U : Finset (Fin N))
    (hc : cols.card=rows.card)
    (r c : (Fin rows.card ⊕ Fin U.card) ≃ Fin N)
    (hr0 : ∀ i,r (Sum.inl i)=rows.orderEmbOfFin rfl i)
    (hr1 : ∀ i,r (Sum.inr i)=U.orderEmbOfFin rfl i)
    (hdis : Disjoint rows U)
    (hA : ∀ k i,M k (c (Sum.inl i))=A k (cols.orderEmbOfFin hc i))
    (hU : ∀ k i,M k (c (Sum.inr i))=if k=U.orderEmbOfFin rfl i then 1 else 0) :
    ∃ ε : ℤ,(ε=1 ∨ ε = -1) ∧ M.det=(ε:R)*minorRC A rows cols := by
  classical
  have he : M.submatrix r c=Matrix.fromBlocks
      (A.submatrix (rows.orderEmbOfFin rfl) (cols.orderEmbOfFin hc))
      (0 : Matrix (Fin rows.card) (Fin U.card) R)
      (A.submatrix (U.orderEmbOfFin rfl) (cols.orderEmbOfFin hc))
      (1 : Matrix (Fin U.card) (Fin U.card) R) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Matrix.submatrix_apply,hr0,hA]
      | inr j =>
        have hne : rows.orderEmbOfFin rfl i≠U.orderEmbOfFin rfl j := by
          intro h
          have hi : rows.orderEmbOfFin rfl i∈rows := (rows.orderIsoOfFin rfl i).property
          have hj : U.orderEmbOfFin rfl j∈U := (U.orderIsoOfFin rfl j).property
          exact Finset.disjoint_left.mp hdis hi (h.symm ▸ hj)
        simp [Matrix.submatrix_apply,hr0,hU,hne]
    | inr i =>
      cases j with
      | inl j => simp [Matrix.submatrix_apply,hr1,hA]
      | inr j =>
        simp [Matrix.submatrix_apply,hr1,hU,Matrix.one_apply,(U.orderEmbOfFin rfl).injective.eq_iff]
  obtain ⟨ε,hε,hdet⟩ := det_reindex_sign M r c
  refine ⟨ε,hε,?_⟩
  rw [hdet,he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,minorRC,dif_pos hc]

end OG.Layer3
