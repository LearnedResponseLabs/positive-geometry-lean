/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellDefs

/-! A counterexample to the frozen `sideForm_affine` statement.
This module does not import either challenge or any admitted theorem. -/
noncomputable section
open scoped Matrix

namespace Laminar.Layer1Counterexample

def zeroCell : Config (0 + 2) 0 := fun _ _ => 0

theorem zeroCell_gp : GeneralPosition zeroCell := by
  intro s hs
  have hc : s.card ≤ 1 := by simpa using hs
  haveI : Subsingleton s := ⟨fun a b => Subtype.ext
    ((Finset.card_le_one.mp hc) a a.property b b.property)⟩
  exact affineIndependent_of_subsingleton ℝ _

theorem zero_one_ne : (0 : Fin (0 + 2)) ≠ 1 := by decide

theorem zeroCell_no_nonzero_normal :
    ¬ ∃ (a : Fin 0 → ℝ) (b : ℝ), a ≠ 0 ∧
      ∀ y, sideForm zeroCell zero_one_ne y = a ⬝ᵥ y + b := by
  rintro ⟨a, _, ha, _⟩
  exact ha (Subsingleton.elim a 0)

/-- The universal proposition is copied from the frozen theorem signature. -/
theorem frozen_sideForm_affine_false :
    ¬ (∀ {k : ℕ} (X : Config (k + 2) k) (_hgp : GeneralPosition X)
      {i j : Fin (k + 2)} (hij : i ≠ j),
      ∃ (a : Fin k → ℝ) (b : ℝ), a ≠ 0 ∧
        ∀ y, sideForm X hij y = a ⬝ᵥ y + b) := by
  intro h
  exact zeroCell_no_nonzero_normal (h zeroCell zeroCell_gp zero_one_ne)

end Laminar.Layer1Counterexample
