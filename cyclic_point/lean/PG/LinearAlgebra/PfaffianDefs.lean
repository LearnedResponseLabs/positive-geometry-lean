/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import TP.Defs

noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra

def IsAlt {R ι : Type*} [CommRing R] (A : Matrix ι ι R) : Prop :=
  A.transpose = -A ∧ ∀ i, A i i = 0

/-- The partner of the first index, in the dimension used by `pf`. -/
def pfPartner {m : ℕ} (j : Fin (2*m+1)) : Fin (2*(m+1)) :=
  ⟨j.val + 1, by omega⟩

/-- Delete zero and its partner, keeping the remaining labels in increasing order. -/
def pfDelete {m : ℕ} (j : Fin (2*m+1)) (i : Fin (2*m)) : Fin (2*(m+1)) :=
  ⟨if i.val < j.val then i.val + 1 else i.val + 2, by split <;> omega⟩

/-- Factorial-free first-row recursion, including the empty matrix. -/
def pf {R : Type*} [CommRing R] : {m : ℕ} → Matrix (Fin (2*m)) (Fin (2*m)) R → R
  | 0, _ => 1
  | m+1, A => ∑ j : Fin (2*m+1),
      (-1 : R)^j.val * A 0 (pfPartner j) * pf (A.submatrix (pfDelete j) (pfDelete j))

end PG.LinearAlgebra
