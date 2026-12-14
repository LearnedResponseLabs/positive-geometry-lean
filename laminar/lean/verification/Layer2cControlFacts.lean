/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillFixtureProofs
import verification.Layer2bControlFacts

noncomputable section
namespace Laminar.Layer2cControls
open Laminar Laminar.FillFixtures Laminar.CellFixtures Laminar.Layer2bControls
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma square_split02 : SplitWitness square Finset.univ ∅ {0,2} (coord 0 - coord 1) := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨1, by simp, by norm_num [coord, square]⟩,
    ⟨3, by simp, by norm_num [coord, square]⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [coord, square, Fin.ext_iff] at *
  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma square_split13 : SplitWitness square Finset.univ ∅ {1,3} squareOther := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨2, by simp, by norm_num [squareOther, coord, square]⟩,
    ⟨0, by simp, by norm_num [squareOther, coord, square]⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [squareOther, coord, square, Fin.ext_iff] at *
  · intro F hF; exact False.elim (Finset.notMem_empty _ hF)

lemma square_children02 : childPts square Finset.univ {0,2} (coord 0 - coord 1) = {0,1,2} ∧
    childPts square Finset.univ {0,2} (-(coord 0 - coord 1)) = {0,2,3} := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [childPts, coord, square, Fin.ext_iff]

lemma square_children13 : childPts square Finset.univ {1,3} squareOther = {1,2,3} ∧
    childPts square Finset.univ {1,3} (-squareOther) = {0,1,3} := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [childPts, squareOther, coord, square, Fin.ext_iff]

lemma square_fill02 : Tiling square Finset.univ ∅ {{0,1,2}, {0,2,3}} {{0,2}} ∧
    Fills square Finset.univ {{0,1,2}, {0,2,3}} := by
  constructor
  · have h := Tiling.split square_split02
      (Tiling.leaf (terminal_of_card_le square _ (by rw [square_children02.1]; decide)))
      (Tiling.leaf (terminal_of_card_le square _ (by rw [square_children02.2]; decide)))
    rw [square_children02.1, square_children02.2] at h
    convert h using 1 <;> decide
  · have hc := (section_iff_cover square square_split02).mp square_section02
    rw [square_children02.1, square_children02.2] at hc
    simpa using fills_union square (fills_leaf square {0,1,2}) (fills_leaf square {0,2,3}) hc

lemma square_fill13 : Tiling square Finset.univ ∅ {{0,1,3}, {1,2,3}} {{1,3}} ∧
    Fills square Finset.univ {{0,1,3}, {1,2,3}} := by
  constructor
  · have h := Tiling.split square_split13
      (Tiling.leaf (terminal_of_card_le square _ (by rw [square_children13.1]; decide)))
      (Tiling.leaf (terminal_of_card_le square _ (by rw [square_children13.2]; decide)))
    rw [square_children13.1, square_children13.2] at h
    convert h using 1 <;> decide
  · have hc := (section_iff_cover square square_split13).mp square_section13
    rw [square_children13.1, square_children13.2] at hc
    simpa [Finset.pair_comm] using fills_union square (fills_leaf square {1,2,3}) (fills_leaf square {0,1,3}) hc

/-- Removing the dimension-three hypothesis reaches two distinct filling tile sets. -/
theorem dimension_three_needed : GeneralPosition square ∧
    Tiling square Finset.univ ∅ {{0,1,2}, {0,2,3}} {{0,2}} ∧
    Fills square Finset.univ {{0,1,2}, {0,2,3}} ∧
    Tiling square Finset.univ ∅ {{0,1,3}, {1,2,3}} {{1,3}} ∧
    Fills square Finset.univ {{0,1,3}, {1,2,3}} ∧
    ({{0,1,2}, {0,2,3}} : Finset (Finset (Fin 4))) ≠ {{0,1,3}, {1,2,3}} :=
  ⟨square_gp, square_fill02.1, square_fill02.2, square_fill13.1, square_fill13.2, by decide⟩

lemma tetraPlus_children014 : childPts tetraPlus Finset.univ {0,1,4} tetraSplitForm = {0,1,3,4} ∧
    childPts tetraPlus Finset.univ {0,1,4} (-tetraSplitForm) = {0,1,2,4} := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [childPts, tetraSplitForm, SeparatorFixtures.axis, tetraPlus, Fin.ext_iff]

lemma tetraPlus_tiling014 : Tiling tetraPlus Finset.univ ∅ {{0,1,3,4}, {0,1,2,4}} {{0,1,4}} := by
  have h := Tiling.split tetraPlus_split014
    (Tiling.leaf (terminal_of_card_le tetraPlus _ (by rw [tetraPlus_children014.1]; decide)))
    (Tiling.leaf (terminal_of_card_le tetraPlus _ (by rw [tetraPlus_children014.2]; decide)))
  simpa [tetraPlus_children014.1, tetraPlus_children014.2] using h

/-- Removing the fill hypothesis reaches an actual split which is not separating. -/
theorem fills_needed : GeneralPosition tetraPlus ∧
    Tiling tetraPlus Finset.univ ∅ {{0,1,3,4}, {0,1,2,4}} {{0,1,4}} ∧
    ({0,1,4} : Finset (Fin 5)) ∈ ({{0,1,4}} : Finset (Finset (Fin 5))) ∧
    ¬ SeparatingIn tetraPlus Finset.univ {0,1,4} ∧
    ¬ Fills tetraPlus Finset.univ {{0,1,3,4}, {0,1,2,4}} := by
  refine ⟨tetraPlus_gp, tetraPlus_tiling014, by simp, tetraPlus_no_separator _, ?_⟩
  intro hf
  exact tetraPlus_no_fill ⟨_, _, tetraPlus_tiling014, hf⟩

end Laminar.Layer2cControls
