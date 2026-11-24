/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.PfaffianDefs
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R S : Type*} [CommRing R] [CommRing S]
theorem pf_diagonal {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (s : Fin (2*m) → R) :
    pf (Matrix.diagonal s * A * Matrix.diagonal s) = (∏ i, s i) * pf A := by sorry
theorem pf_map {m : ℕ} (f : R →+* S) (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf (A.map f) = f (pf A) := by sorry
theorem pf_sq_two (A : Matrix (Fin 2) (Fin 2) R) (hA : IsAlt A) :
    pf (m := 1) A ^ 2 = A.det := by sorry
end PG.LinearAlgebra
