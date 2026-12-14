/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellDefs
noncomputable section
namespace Laminar.CellFixtures
open Laminar

def tetraPlus : Config 5 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, 1/5]]

def threeFacets : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}

def twoFacets : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}}

end Laminar.CellFixtures
