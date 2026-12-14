/- SPDX-License-Identifier: Apache-2.0 -/
import OG.Layer3.ColumnExpansion
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.Layer3

/-- Build the terminal-column equivalence from unique labelled columns. -/
noncomputable def labelledColumnsEquiv {N k l : ℕ}
    (a : Fin k → Fin N) (u : Fin l → Fin N)
    (ha : Function.Injective a) (hu : Function.Injective u)
    (hd : ∀ i j, a i ≠ u j)
    (hs : ∀ c, (∃ i, a i = c) ∨ ∃ j, u j = c) :
    (Fin k ⊕ Fin l) ≃ Fin N :=
  Equiv.ofBijective (Sum.elim a u) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (ha h)
        | inr j => exact False.elim (hd i j h)
      | inr i =>
        cases y with
        | inl j => exact False.elim (hd j i h.symm)
        | inr j => exact congrArg Sum.inr (hu h)
    · intro c
      rcases hs c with ⟨i,hi⟩ | ⟨j,hj⟩
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr j, hj⟩)

theorem labelled_unit_column_minor {R : Type*} [CommRing R] {N : ℕ}
    (A M : Matrix (Fin N) (Fin N) R) (rows cols U : Finset (Fin N))
    (hc : cols.card=rows.card) (hd : Disjoint rows U) (hcover : rows ∪ U=Finset.univ)
    (a : Fin rows.card → Fin N) (u : Fin U.card → Fin N)
    (ha : Function.Injective a) (hu : Function.Injective u)
    (had : ∀ i j, a i ≠ u j)
    (hall : ∀ c, (∃ i, a i=c) ∨ ∃ j, u j=c)
    (hA : ∀ k i, M k (a i)=A k (cols.orderEmbOfFin hc i))
    (hU : ∀ k i, M k (u i)=if k=U.orderEmbOfFin rfl i then 1 else 0) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧ M.det=(ε:R)*minorRC A rows cols := by
  apply unit_column_minor A M rows cols U hc (partitionEquiv rows U hd hcover)
    (labelledColumnsEquiv a u ha hu had hall)
  · intro i; rfl
  · intro i; rfl
  · exact hd
  · exact hA
  · exact hU

/-- Terminal columns specified by their labels, with no chosen index bijections required. -/
theorem labelled_minor {R : Type*} [CommRing R] {N : ℕ}
    (A M : Matrix (Fin N) (Fin N) R) (rows cols U : Finset (Fin N))
    (hc : cols.card=rows.card) (hd : Disjoint rows U) (hcover : rows ∪ U=Finset.univ)
    (label : Fin N → Fin N) (mode : Fin N → Prop) [DecidablePred mode]
    (ha : ∀ a b, mode a → mode b → label a=label b → a=b)
    (hu : ∀ a b, ¬mode a → ¬mode b → label a=label b → a=b)
    (has : ∀ x, x∈cols ↔ ∃ c, mode c ∧ label c=x)
    (hus : ∀ x, x∈U ↔ ∃ c, ¬mode c ∧ label c=x)
    (hA : ∀ k c, mode c → M k c=A k (label c))
    (hU : ∀ k c, ¬mode c → M k c=if k=label c then 1 else 0) :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧ M.det=(ε:R)*minorRC A rows cols := by
  classical
  have hexA (i : Fin rows.card) : ∃ c, mode c ∧ label c=cols.orderEmbOfFin hc i :=
    (has _).mp (cols.orderIsoOfFin hc i).property
  have hexU (i : Fin U.card) : ∃ c, ¬mode c ∧ label c=U.orderEmbOfFin rfl i :=
    (hus _).mp (U.orderIsoOfFin rfl i).property
  let a : Fin rows.card → Fin N := fun i => Classical.choose (hexA i)
  let u : Fin U.card → Fin N := fun i => Classical.choose (hexU i)
  have hap (i) : mode (a i) ∧ label (a i)=cols.orderEmbOfFin hc i := Classical.choose_spec (hexA i)
  have hup (i) : ¬mode (u i) ∧ label (u i)=U.orderEmbOfFin rfl i := Classical.choose_spec (hexU i)
  apply labelled_unit_column_minor A M rows cols U hc hd hcover a u
  · intro i j h
    apply (cols.orderEmbOfFin hc).injective
    rw [← (hap i).2,← (hap j).2,h]
  · intro i j h
    apply (U.orderEmbOfFin rfl).injective
    rw [← (hup i).2,← (hup j).2,h]
  · intro i j h
    exact (hup j).1 (h ▸ (hap i).1)
  · intro c
    by_cases hm : mode c
    · have hx : label c∈cols := (has _).mpr ⟨c,hm,rfl⟩
      let i := (cols.orderIsoOfFin hc).symm ⟨label c,hx⟩
      have hi : cols.orderEmbOfFin hc i=label c := by
        change ((cols.orderIsoOfFin hc) ((cols.orderIsoOfFin hc).symm ⟨label c,hx⟩)).val=label c
        simp
      exact Or.inl ⟨i,ha _ _ (hap i).1 hm ((hap i).2.trans hi)⟩
    · have hx : label c∈U := (hus _).mpr ⟨c,hm,rfl⟩
      let i := (U.orderIsoOfFin rfl).symm ⟨label c,hx⟩
      have hi : U.orderEmbOfFin rfl i=label c := by
        change ((U.orderIsoOfFin rfl) ((U.orderIsoOfFin rfl).symm ⟨label c,hx⟩)).val=label c
        simp
      exact Or.inr ⟨i,hu _ _ (hup i).1 hm ((hup i).2.trans hi)⟩
  · intro k i
    rw [hA k (a i) (hap i).1,(hap i).2]
  · intro k i
    rw [hU k (u i) (hup i).1,(hup i).2]

end OG.Layer3
