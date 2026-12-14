/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionDefs

/-! # Laminar, layer 2b: definitions (to be frozen in `Laminar/SeparatorDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- `τ` is a separating simplex of the hull of `S` (the paper's `prop:anyhull`): `k` labels of `S`, each a vertex of
the hull, not a facet (points of `S` lie strictly on both sides of its hyperplane), whose hyperplane meets the hull
exactly in the hull of `τ`. The hyperplane is the zero set of an affine form vanishing on `τ`. -/
def SeparatingIn (X : Config n k) (S τ : Finset (Fin n)) : Prop :=
  τ ⊆ S ∧ τ.card = k ∧
    (∀ a ∈ τ, X a ∉ convexHull ℝ (X '' ((S.erase a : Finset (Fin n)) : Set (Fin n)))) ∧
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ τ, g (X a) = 0) ∧ (∃ a ∈ S, 0 < g (X a)) ∧ (∃ b ∈ S, g (X b) < 0) ∧
      convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} = convexHull ℝ (X '' (τ : Set (Fin n)))

end Laminar
