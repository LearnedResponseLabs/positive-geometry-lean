/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorDefs

/-! # Laminar, layer 2c: definitions (to be frozen in `Laminar/FillDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n k : ℕ}

/-- A laminar split tiling of the cell `C` with inherited facets `inh` (the paper's Definition 2.1): a terminal cell is
its own tile; a cell with an admissible split is split along one, and both children are tiled. `Tiling X C inh T Sp`
records the tiles `T` (label sets) and the split simplices `Sp`. The other child of a split is the positive child of
`-g`, as in `Reached`. -/
inductive Tiling (X : Config n k) :
    Finset (Fin n) → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop
  | leaf {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} :
      Terminal X C inh → Tiling X C inh {C} ∅
  | split {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
      {T₁ T₂ Sp₁ Sp₂ : Finset (Finset (Fin n))} :
      SplitWitness X C inh τ g →
      Tiling X (childPts X C τ g) (childInh X C inh τ g) T₁ Sp₁ →
      Tiling X (childPts X C τ (-g)) (childInh X C inh τ (-g)) T₂ Sp₂ →
      Tiling X C inh (T₁ ∪ T₂) (insert τ (Sp₁ ∪ Sp₂))

/-- The tiles `T` fill the hull of `C`: their hulls cover it (the paper's "fills `conv X`": no pocket). -/
def Fills (X : Config n k) (C : Finset (Fin n)) (T : Finset (Finset (Fin n))) : Prop :=
  (⋃ t ∈ T, convexHull ℝ (X '' (t : Set (Fin n)))) = convexHull ℝ (X '' (C : Set (Fin n)))

/-- The cells reached from the whole configuration by cutting along separating simplices only, each an admissible
split of the cell it cuts. -/
inductive SepReached (X : Config n k) : Finset (Fin n) → Finset (Finset (Fin n)) → Prop
  | root : SepReached X Finset.univ ∅
  | split {C : Finset (Fin n)} {inh : Finset (Finset (Fin n))} {τ : Finset (Fin n)} {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} :
      SepReached X C inh → SeparatingIn X C τ → SplitWitness X C inh τ g →
      SepReached X (childPts X C τ g) (childInh X C inh τ g)

/-- A piece of the hull (the paper's `prop:anyhull`(a)): a cell reached by cutting along separating simplices that has
no separating simplex of its own, with the separating simplices it was cut along as inherited facets. -/
def Piece (X : Config n k) (C : Finset (Fin n)) (inh : Finset (Finset (Fin n))) : Prop :=
  SepReached X C inh ∧ ∀ τ : Finset (Fin n), ¬ SeparatingIn X C τ

end Laminar
