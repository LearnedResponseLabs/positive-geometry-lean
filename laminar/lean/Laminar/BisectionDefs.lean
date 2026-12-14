/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellDefs

/-! # Laminar, layer 2a: definitions (to be frozen in `Laminar/BisectionDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- An affine form `g` witnesses an admissible split of the cell `C`, with inherited facets `inh`, along the `k`
labels `τ`: `g` vanishes on `τ`, takes both strict signs on points of `C`, and vanishes nowhere on the relative
interior of an inherited facet. In general position the zero set of such a `g` is the hyperplane through `τ`. -/
def SplitWitness (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) (τ : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  τ ⊆ C ∧ τ.card = k ∧ (∀ a ∈ τ, g (X a) = 0) ∧ (∃ a ∈ C, 0 < g (X a)) ∧ (∃ b ∈ C, g (X b) < 0) ∧
    ∀ F ∈ inh, ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (F : Set (Fin n)))), g y ≠ 0

/-- `τ` is an admissible split of the cell `C` with inherited facets `inh`. -/
def AdmissibleSplit (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) (τ : Finset (Fin n)) :
    Prop :=
  ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, SplitWitness X C inh τ g

/-- A cell is terminal when it has no admissible split. -/
def Terminal (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) : Prop :=
  ∀ τ : Finset (Fin n), ¬ AdmissibleSplit X C inh τ

/-- The child of a split on the positive side of `g`: the points of `C` where `g` is positive, together with `τ`. -/
def childPts (X : Config n k) (C τ : Finset (Fin n)) (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Finset (Fin n) :=
  C.filter (fun a => 0 < g (X a)) ∪ τ

/-- The child's inherited facets: `τ`, and the inherited facets of the parent that the child contains. -/
def childInh (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) (τ : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) : Finset (Finset (Fin n)) :=
  insert τ (inh.filter (· ⊆ childPts X C τ g))

/-- The cells reached by a sequence of admissible splits from the whole configuration, which has no inherited facets.
The other child of a split is the positive child of `-g`. -/
inductive Reached (X : Config n k) : Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | root : Reached X Finset.univ ∅
  | split {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {τ : Finset (Fin n)}
      {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} :
      Reached X C inh → SplitWitness X C inh τ g → Reached X (childPts X C τ g) (childInh X C inh τ g)

/-- `F` is a supporting facet of the cell `C`: `k` labels of `C` with an affine form vanishing on them and positive at
every other point of `C`. -/
def SupportingIn (X : Config n k) (C F : Finset (Fin n)) : Prop :=
  F ⊆ C ∧ F.card = k ∧
    ∃ g : (Fin k → ℝ) →ᵃ[ℝ] ℝ, (∀ a ∈ F, g (X a) = 0) ∧ ∀ c ∈ C, c ∉ F → 0 < g (X c)

/-- A cell of `k + 2` labels as a configuration of its own, its labels in increasing order. -/
def cellConfig (X : Config n k) (C : Finset (Fin n)) (hC : C.card = k + 2) : Config (k + 2) k :=
  fun i => X (C.orderEmbOfFin hC i)

/-- The inherited facets of such a cell, relabelled. -/
def cellInh (C : Finset (Fin n)) (hC : C.card = k + 2) (inh : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (k + 2))) :=
  inh.image fun F => Finset.univ.filter fun i => C.orderEmbOfFin hC i ∈ F

end Laminar
