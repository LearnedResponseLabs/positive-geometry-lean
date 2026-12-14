/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

/-! # Laminar, layer 4: definitions (to be frozen in `Laminar/FrozenDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

open Classical in
/-- The labels outside `V` whose points lie in the interior of the hull of `T`: the paper's `A_T`, when `T` is a
simplex of the stacking triangulation of `V`. -/
def interiorPts (X : Config n k) (V T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun a => a ∉ V ∧ X a ∈ interior (convexHull ℝ (X '' (T : Set (Fin n))))

/-- The number of facets of `T` on the boundary of the hull of `X`: the `k`-subsets of `T` that are supporting facets
of the whole configuration (the paper's `h`). -/
def hullFacetCount (X : Config n k) (T : Finset (Fin n)) : ℕ :=
  {F : Finset (Fin n) | F ⊆ T ∧ F.card = k ∧ SupportingIn X Finset.univ F}.ncard

/-- `a` and `b` span an edge of the hull of `C`: two distinct labels of `C` with an affine form vanishing at both and
positive at every other point of `C`. -/
def CoreEdge (X : Config n k) (C : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ C ∧ b ∈ C ∧ a ≠ b ∧
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, g (X a) = 0 ∧ g (X b) = 0 ∧ ∀ c ∈ C, c ≠ a → c ≠ b → 0 < g (X c)

/-- A capping of the core `C` (the paper's `prop:anyhull`(b)): labels added one at a time, each strictly beyond
exactly one supporting facet of the current hull and strictly inside every other, that facet lying in the core.
`caps` records the cap simplices `F ∪ {p}`. -/
inductive Capping (X : Config n k) (C : Finset (Fin n)) : Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | core : Capping X C C ∅
  | cap {S F : Finset (Fin n)} {caps : Finset (Finset (Fin n))} {p : Fin n} :
      Capping X C S caps → p ∉ S → F ⊆ C → BeyondOnly X S F p →
        Capping X C (insert p S) (insert (insert p F) caps)

end Laminar

