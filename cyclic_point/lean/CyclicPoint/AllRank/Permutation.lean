/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.AllRank.Defs
noncomputable section
open CyclicPoint.Layer7
namespace CyclicPoint.AllRank
variable {q : ℕ}
theorem oddRootPoly_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    oddRootPoly (d ∘ σ) = oddRootPoly d := by
  unfold oddRootPoly
  simp_rw [esymm_perm]
lemma oddCharpoly_perm (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    oddCharpoly (d ∘ σ) = oddCharpoly d := by
  unfold oddCharpoly
  simp_rw [esymm_perm]
end CyclicPoint.AllRank
