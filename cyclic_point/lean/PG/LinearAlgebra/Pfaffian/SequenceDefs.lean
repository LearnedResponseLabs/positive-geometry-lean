/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Algebra
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
/-- Pairing recursion on tuples. Odd lengths are zero; even lengths have the
same normalization as the frozen matrix Pfaffian. -/
def pairingRec {R α : Type*} [CommRing R] (A : α → α → R) :
    {n : ℕ} → (Fin n → α) → R
  | 0, _ => 1
  | 1, _ => 0
  | n+2, v => ∑ j : Fin (n+1), (-1 : R)^j.val * A (v 0) (v j.succ) *
      pairingRec A (fun i => v (j.succAbove i).succ)
end PG.LinearAlgebra
