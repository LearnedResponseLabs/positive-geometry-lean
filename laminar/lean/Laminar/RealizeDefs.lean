/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs

/-! # Laminar, layer 6 (batch 2b): definitions (to be frozen in `Laminar/RealizeDefs.lean`)

Sections across realizations (the paper's `prop:realizations`, LTC-21 to LTC-23): fix the labelled tiles of a stacked
fill by tetrahedra and vary the configuration in `ℝ³` among those whose stacking triangulation has exactly these tiles.
The path clause of `prop:realizations`(a), `prop:coexist` and the geometric half of `prop:twosections` are left for
later batches. Labels are zero-based. -/

noncomputable section
open scoped Matrix

namespace Laminar

variable {n : ℕ}

/-- A realization of the labelled tiles `K` in `ℝ³`: a configuration in general position with a stacking of all its
labels whose stacking triangulation is `K`. -/
def Realizes (X : Config n 3) (K : Finset (Finset (Fin n))) : Prop :=
  GeneralPosition X ∧ Stacking X Finset.univ K

/-- The colouring of a spine: the colour class of `a` is exactly `{a, b}` for a spine `a b` of `K`. -/
def SpineColouring (K : Finset (Finset (Fin n))) (c : Fin n → Bool) : Prop :=
  ∃ a b, IsSpine K a b ∧ ∀ i, (c i = c a ↔ i = a ∨ i = b)

end Laminar

