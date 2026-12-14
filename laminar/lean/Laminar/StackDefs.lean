/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillDefs

/-! # Laminar, layer 3: definitions (to be frozen in `Laminar/StackDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- `p` lies strictly beyond the supporting facet `F` of the hull of `S` and strictly inside every other supporting
facet: each affine form vanishing on `F` and positive on the rest of `S` is negative at `p`, and each affine form
vanishing on another supporting facet `G` and positive on the rest of `S` is positive at `p`. -/
def BeyondOnly (X : Config n k) (S F : Finset (Fin n)) (p : Fin n) : Prop :=
  SupportingIn X S F ∧
    (∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ F, g (X a) = 0) → (∀ c ∈ S, c ∉ F → 0 < g (X c)) → g (X p) < 0) ∧
    ∀ G : Finset (Fin n), SupportingIn X S G → G ≠ F →
      ∀ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ G, g (X a) = 0) → (∀ c ∈ S, c ∉ G → 0 < g (X c)) → 0 < g (X p)

/-- A stacking of the labels `S` with stacking triangulation `K`: `k + 1` labels are a simplex; a label `p` placed
strictly beyond exactly one supporting facet `F` of the hull of `S`, and strictly inside every other, is stacked on
`F`, adding the simplex `F ∪ {p}`. In general position, `X` has a stacking of all its labels exactly when it is in
convex position with a stacked boundary (the paper's `prop:whichk`); see the request for the argument. -/
inductive Stacking (X : Config n k) : Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | simplex {S : Finset (Fin n)} : S.card = k + 1 → Stacking X S {S}
  | stack {S F : Finset (Fin n)} {K : Finset (Finset (Fin n))} {p : Fin n} :
      Stacking X S K → p ∉ S → BeyondOnly X S F p → Stacking X (insert p S) (insert (insert p F) K)

/-- The adjacency of the pieces of the hull (the paper's `prop:anyhull`(a)): two distinct pieces are adjacent when
they share a separating simplex of the hull. -/
def pieceGraph (X : Config n k) : SimpleGraph {C : Finset (Fin n) // ∃ inh, Piece X C inh} :=
  SimpleGraph.fromRel fun A B => ∃ σ : Finset (Fin n), SeparatingIn X Finset.univ σ ∧ σ ⊆ A.1 ∧ σ ⊆ B.1

/-- All maximal minors of the homogeneous `4 × n` matrix with columns `(1, x_i)`, in increasing column order, are
positive (the paper's `cor:positive`). -/
def AllPositive (X : Config n 3) : Prop :=
  ∀ s : Fin 4 → Fin n, StrictMono s → 0 < orient X s

/-- The tiles of the positive fill of `m + 4` points: `{0, j + 1, j + 2, m + 3}` for `j ≤ m`, the paper's
`{x_1, x_i, x_{i+1}, x_n}` with labels from 0. -/
def positiveTiles (m : ℕ) : Finset (Finset (Fin (m + 4))) :=
  Finset.univ.image fun j : Fin (m + 1) =>
    ({0, ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩, ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩, Fin.last (m + 3)} :
      Finset (Fin (m + 4)))

end Laminar
