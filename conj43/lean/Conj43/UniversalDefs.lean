/- SPDX-License-Identifier: Apache-2.0 -/
import Conj43.LipschitzDefs

noncomputable section
namespace Conj43
variable {n : ℕ}

/-- The directed triangle: the top cell of `Gr(2,3)`, one-based `ā = (3,1,2)`, residue permutation `p ↦ p − 1`. -/
def triangleBAP : LooplessBAP 3 := ⟨(finRotate 3).symm⟩

/-- The angular-margin region: every crossing angle is at least `η`. -/
def marginSet (F : LooplessBAP n) (η : ℝ) : Set (Fin n → ℝ) :=
  {θ | ∀ p q, CrossEdge F p q → η ≤ delta θ (p, q)}

end Conj43
