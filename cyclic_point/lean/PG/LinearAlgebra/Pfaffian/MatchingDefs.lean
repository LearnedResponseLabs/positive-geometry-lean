/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.PfaffianDefs
noncomputable section
namespace PG.LinearAlgebra
/-- Canonical perfect matchings: match the least label to its partner, then
match the increasing complement. Every choice has multiplicity one. -/
def PfMatching : ℕ → Type
  | 0 => Unit
  | m+1 => Fin (2*m+1) × PfMatching m
instance matchingFintype : (m : ℕ) → Fintype (PfMatching m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => by
    letI := matchingFintype m
    exact inferInstanceAs (Fintype (Fin (2*m+1) × PfMatching m))
/-- Endpoints of a matching, false for the first and true for the second. -/
def matchingVertex : {m : ℕ} → PfMatching m → Fin m × Bool → Fin (2*m)
  | 0, _, x => Fin.elim0 x.1
  | m+1, M, x => Fin.cases (if x.2 then pfPartner M.1 else 0)
      (fun i => pfDelete M.1 (matchingVertex M.2 (i,x.2))) x.1
/-- The sign exponent accumulated while moving partners beside the least label. -/
def matchingParity : {m : ℕ} → PfMatching m → ℕ
  | 0, _ => 0
  | _+1, M => M.1.val + matchingParity M.2
end PG.LinearAlgebra
