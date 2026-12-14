/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.ColourDefs
import Laminar.StackFacesStacking

noncomputable section
open scoped Matrix
namespace Laminar
variable {n : ℕ}

theorem tetStack_of_stacking (X : Config n 3) (hgp : GeneralPosition X) {S : Finset (Fin n)}
    {K : Finset (Finset (Fin n))} (h : Stacking X S K) : TetStack S K := by
  induction h with
  | simplex hc => exact TetStack.tile hc
  | @stack S F K p h hp hb ih =>
    obtain ⟨hFc, hFu⟩ := (stacking_facets X hgp h F).mp hb.1
    exact TetStack.stack ih hp hFc hFu

end Laminar
