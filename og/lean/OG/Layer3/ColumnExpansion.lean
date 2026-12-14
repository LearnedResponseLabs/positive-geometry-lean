/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.UnitColumns
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.Layer3

noncomputable def mixColumns {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Finset n) (U V : Matrix n n R) : Matrix n n R := fun r c => if c∈Z then U r c else V r c

theorem column_subset_expansion {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M U V : Matrix n n R) (C : Finset n)
    (hM : ∀ r c,M r c=if c∈C then U r c+V r c else V r c) :
    M.det=∑ Z∈C.powerset,(mixColumns Z U V).det := by
  classical
  let u : n → n → R := fun c r => U r c
  let v : n → n → R := fun c r => V r c
  have hh := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_piecewise_add u v C
  change Matrix.det (C.piecewise (u+v) v)=∑ Z∈C.powerset,Matrix.det (Z.piecewise u v) at hh
  have hleft : C.piecewise (u+v) v=Mᵀ := by
    ext c r
    by_cases hc : c∈C <;> simp [Finset.piecewise,hc,u,v,Matrix.transpose_apply,hM]
  have hright (Z : Finset n) : Z.piecewise u v=(mixColumns Z U V)ᵀ := by
    ext c r
    by_cases hc : c∈Z <;> simp [Finset.piecewise,hc,u,v,Matrix.transpose_apply,mixColumns]
  simp_rw [hleft,hright,Matrix.det_transpose] at hh
  exact hh

noncomputable def partitionEquiv {N : ℕ} (A B : Finset (Fin N)) (hd : Disjoint A B)
    (hu : A∪B=Finset.univ) : (Fin A.card ⊕ Fin B.card) ≃ Fin N :=
  Equiv.ofBijective (Sum.elim (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl ((A.orderEmbOfFin rfl).injective h)
        | inr b =>
          change A.orderEmbOfFin rfl a=B.orderEmbOfFin rfl b at h
          have ha : A.orderEmbOfFin rfl a∈A := (A.orderIsoOfFin rfl a).property
          have hb : B.orderEmbOfFin rfl b∈B := (B.orderIsoOfFin rfl b).property
          exact False.elim (Finset.disjoint_left.mp hd ha (h.symm ▸ hb))
      | inr a =>
        cases b with
        | inl b =>
          change B.orderEmbOfFin rfl a=A.orderEmbOfFin rfl b at h
          have ha : B.orderEmbOfFin rfl a∈B := (B.orderIsoOfFin rfl a).property
          have hb : A.orderEmbOfFin rfl b∈A := (A.orderIsoOfFin rfl b).property
          exact False.elim (Finset.disjoint_left.mp hd hb (h ▸ ha))
        | inr b => exact congrArg Sum.inr ((B.orderEmbOfFin rfl).injective h)
    · intro x
      have hx : x∈A∪B := by rw [hu];simp
      rcases Finset.mem_union.mp hx with hx|hx
      · refine ⟨Sum.inl ((A.orderIsoOfFin rfl).symm ⟨x,hx⟩),?_⟩
        change ((A.orderIsoOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨x,hx⟩)).val=x
        simp
      · refine ⟨Sum.inr ((B.orderIsoOfFin rfl).symm ⟨x,hx⟩),?_⟩
        change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨x,hx⟩)).val=x
        simp)

end OG.Layer3
