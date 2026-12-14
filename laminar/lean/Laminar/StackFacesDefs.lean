/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackDefs

/-! # Laminar, stacked boundaries in face-lattice form: definitions (to be frozen in `Laminar/StackFacesDefs.lean`)
and the frozen statements (to be frozen in `Challenge/LaminarStackedFaces.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- `F` labels a face of the hull of the labels `S`: `F ⊆ S`, and some affine form vanishes on the points of `F` and is
positive at every other point of `S`. These are the label sets of the faces of `conv S`, its face lattice. `∅` and `S`
are faces, and in general position a face with `k` labels is a supporting facet (`SupportingIn`). -/
def HullFaceIn (X : Config n k) (S F : Finset (Fin n)) : Prop :=
  F ⊆ S ∧ ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ F, g (X a) = 0) ∧ ∀ c ∈ S, c ∉ F → 0 < g (X c)

/-- The graph of the hull of `X`: two distinct labels are adjacent when they span a face, an edge of `conv X`
(`fromRel` symmetrizes; `{a, b} = {b, a}`, so adjacency is `a ≠ b ∧ HullFaceIn X Finset.univ {a, b}`). -/
def hullGraph (X : Config n k) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => HullFaceIn X Finset.univ {a, b}

/-- The subgraph of `G` induced on `S` reduces to the complete graph on `k + 1` vertices by repeatedly deleting a vertex
of degree `k`, its degree counted among the remaining vertices. -/
inductive DegreeReduces (G : SimpleGraph (Fin n)) (k : ℕ) : Finset (Fin n) → Prop
  | clique {S : Finset (Fin n)} :
      S.card = k + 1 → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) → DegreeReduces G k S
  | delete {S : Finset (Fin n)} {v : Fin n} :
      v ∈ S → {w | w ∈ S ∧ G.Adj v w}.ncard = k → DegreeReduces G k (S.erase v) → DegreeReduces G k S

/-- The paper's stacked boundary (`prop:which`, `prop:whichk`): the graph of `conv X` reduces to `K_{k+1}` by repeatedly
deleting vertices of degree `k`. -/
def StackedBoundary (X : Config n k) : Prop :=
  DegreeReduces (hullGraph X) k Finset.univ

end Laminar
