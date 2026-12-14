/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellFixtures
noncomputable section
open scoped Matrix
namespace Laminar
variable {k : ℕ}

theorem cellCircuit_ne_zero (X : Config (k + 2) k) (hgp : GeneralPosition X) (i : Fin (k + 2)) :
    cellCircuit X i ≠ 0 := by
  sorry

theorem posSide_nonempty (X : Config (k + 2) k) (hgp : GeneralPosition X) : (posSide X).Nonempty := by
  sorry

theorem negSide_nonempty (X : Config (k + 2) k) (hgp : GeneralPosition X) : (negSide X).Nonempty := by
  sorry

theorem sideForm_affine (X : Config (k + 2) k) (hk : 0 < k) (hgp : GeneralPosition X) {i j : Fin (k + 2)}
    (hij : i ≠ j) :
    ∃ (a : Fin k → ℝ) (b : ℝ), a ≠ 0 ∧ ∀ y, sideForm X hij y = a ⬝ᵥ y + b := by
  sorry

theorem sideForm_others (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) (m : Fin k) :
    sideForm X hij (X (othersOf hij m)) = 0 := by
  sorry

theorem sideForm_ne_zero (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    sideForm X hij (X i) ≠ 0 ∧ sideForm X hij (X j) ≠ 0 := by
  sorry

theorem circuit_side_relation (X : Config (k + 2) k) {i j : Fin (k + 2)} (hij : i ≠ j) :
    cellCircuit X i * sideForm X hij (X i) + cellCircuit X j * sideForm X hij (X j) = 0 := by
  sorry

theorem splitPair_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    SplitPair X hij ↔ 0 < cellCircuit X i * cellCircuit X j := by
  sorry

theorem splitPairs_card (X : Config (k + 2) k) (hgp : GeneralPosition X) :
    (splitPairs X).card = (posSide X).card.choose 2 + (negSide X).card.choose 2 := by
  sorry

theorem split_covers_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j)
    (hs : SplitPair X hij) :
    hull X = convexHull ℝ (X '' {m | m ≠ j}) ∪ convexHull ℝ (X '' {m | m ≠ i}) ↔
      ({i, j} = posSide X ∨ {i, j} = negSide X) := by
  sorry

theorem supporting_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j) :
    0 < sideForm X hij (X i) * sideForm X hij (X j) ↔ cellCircuit X i * cellCircuit X j < 0 := by
  sorry

theorem avoids_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) {i j : Fin (k + 2)} (hij : i ≠ j)
    (hs : SplitPair X hij) (Fs : Finset (Fin (k + 2))) (hF : Supporting X Fs) :
    Avoids X hij Fs ↔ ¬ (i ∈ Fs ∧ j ∈ Fs) := by
  sorry

theorem side_admissible_iff {α : Type*} [DecidableEq α] (S A : Finset α) (hA : A ⊆ S) :
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ A ⊆ {i, j}) ↔ 2 ≤ S.card ∧ A.card ≤ 2 := by
  sorry

theorem frozen_iff (X : Config (k + 2) k) (hgp : GeneralPosition X) (inh : Finset (Finset (Fin (k + 2))))
    (hinh : ∀ Fs ∈ inh, Supporting X Fs) :
    Frozen X inh ↔
      ((posSide X).card ≤ 1 ∨ 3 ≤ (touched (posSide X) inh).card) ∧
        ((negSide X).card ≤ 1 ∨ 3 ≤ (touched (negSide X) inh).card) := by
  sorry

end Laminar
namespace Laminar.CellFixtures
open Laminar

theorem tetraPlus_gp : GeneralPosition tetraPlus := by
  sorry

theorem tetraPlus_sides : posSide tetraPlus = {4} ∧ negSide tetraPlus = {0, 1, 2, 3} := by
  sorry

theorem tetraPlus_splits : (splitPairs tetraPlus).card = 6 := by
  sorry

theorem tetraPlus_supporting : ∀ Fs ∈ threeFacets, Supporting tetraPlus Fs := by
  sorry

theorem tetraPlus_frozen : Frozen tetraPlus threeFacets := by
  sorry

theorem tetraPlus_not_frozen : ¬ Frozen tetraPlus twoFacets := by
  sorry

end Laminar.CellFixtures
