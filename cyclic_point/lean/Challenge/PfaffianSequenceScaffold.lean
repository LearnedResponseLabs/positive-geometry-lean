/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.SequenceDefs
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R α : Type*} [CommRing R]
theorem pf_eq_pairingRec {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf A = pairingRec A id := by sorry

theorem pairingRec_twoRow {n : ℕ} (A : α → α → R) (v : Fin (n+4) → α) :
    pairingRec A v =
      A (v 0) (v 1) * pairingRec A (fun i : Fin (n+2) => v i.succ.succ) +
      ∑ i : Fin (n+1), ∑ j ≥ i,
        (-1 : R)^(i.val+j.val+1) *
          (A (v 0) (v i.castSucc.succ.succ) * A (v 1) (v j.succ.succ.succ) -
           A (v 0) (v j.succ.succ.succ) * A (v 1) (v i.castSucc.succ.succ)) *
          pairingRec A (fun k => v (i.castSucc.succAbove (j.succAbove k)).succ.succ) := by sorry
end PG.LinearAlgebra
