/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Defs

/-! # Laminar, layer 1: definitions (to be frozen in `Laminar/CellDefs.lean`) -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {k : ℕ}

/-- The circuit of a cell of `k + 2` labelled points: layer 0's `circuitCoeff` with the identity labelling. -/
def cellCircuit (X : Config (k + 2) k) : Fin (k + 2) → ℝ :=
  circuitCoeff X id

/-- The positive side of the dependence. -/
def posSide (X : Config (k + 2) k) : Finset (Fin (k + 2)) :=
  Finset.univ.filter fun i => 0 < cellCircuit X i

/-- The negative side of the dependence. -/
def negSide (X : Config (k + 2) k) : Finset (Fin (k + 2)) :=
  Finset.univ.filter fun i => cellCircuit X i < 0

lemma card_others {i j : Fin (k + 2)} (hij : i ≠ j) : ((Finset.univ : Finset (Fin (k + 2))) \ {i, j}).card = k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  omega

/-- The `k` labels other than the distinct labels `i` and `j`, in increasing order. -/
def othersOf {i j : Fin (k + 2)} (hij : i ≠ j) : Fin k → Fin (k + 2) :=
  fun m => ((Finset.univ \ {i, j}).orderEmbOfFin (card_others hij) m)

/-- The affine form of the hyperplane through the other `k` labels: the orientation of those labels, in increasing
order, followed by `y`. -/
def sideForm (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) (y : Fin k → ℝ) : ℝ :=
  (homog (Fin.snoc (α := fun _ => Fin k → ℝ) (fun m => X (othersOf hij m)) y)).det

/-- `i` and `j` lie strictly on opposite sides of the hyperplane through the other labels, so that hyperplane splits
the cell into the two simplices without `j` and without `i`. -/
def SplitPair (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) : Prop :=
  sideForm X hij (X i) * sideForm X hij (X j) < 0

/-- The split pairs of a cell, as unordered pairs. -/
def splitPairs (X : Config (k + 2) k) : Finset (Finset (Fin (k + 2))) := by
  classical
  exact (Finset.univ.powersetCard 2).filter fun p => ∃ (i j : Fin (k + 2)) (hij : i ≠ j), p = {i, j} ∧ SplitPair X hij

/-- `Fs` is a supporting facet of the cell: `k` labels whose two complementary labels lie strictly on one side of the
hyperplane through them. -/
def Supporting (X : Config (k + 2) k) (Fs : Finset (Fin (k + 2))) : Prop :=
  Fs.card = k ∧ ∀ (i j : Fin (k + 2)) (hij : i ≠ j), i ∉ Fs → j ∉ Fs → 0 < sideForm X hij (X i) * sideForm X hij (X j)

/-- The split along the pair `i, j` avoids the relative interior of the facet `Fs`. -/
def Avoids (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) (Fs : Finset (Fin (k + 2))) : Prop :=
  ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (X '' (Fs : Set (Fin (k + 2))))), sideForm X hij y ≠ 0

/-- A cell is frozen for a family of inherited facets: every split cuts the relative interior of one of them. -/
def Frozen (X : Config (k + 2) k) (inh : Finset (Finset (Fin (k + 2)))) : Prop :=
  ∀ (i j : Fin (k + 2)) (hij : i ≠ j), SplitPair X hij → ∃ Fs ∈ inh, ¬ Avoids X hij Fs

/-- The labels of a dependence side that some inherited facet omits. -/
def touched (S : Finset (Fin (k + 2))) (inh : Finset (Finset (Fin (k + 2)))) : Finset (Fin (k + 2)) :=
  S.filter fun a => ∃ Fs ∈ inh, a ∉ Fs

end Laminar
