/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.MatchingDefs
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]
theorem matchingVertex_bijective {m : ℕ} (M : PfMatching m) :
    Function.Bijective (matchingVertex M) := by sorry
theorem pf_matching_sum {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf A = ∑ M : PfMatching m, (-1 : R)^(matchingParity M) *
      ∏ i : Fin m, A (matchingVertex M (i,false)) (matchingVertex M (i,true)) := by sorry
end PG.LinearAlgebra
