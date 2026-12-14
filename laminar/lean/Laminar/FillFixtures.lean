/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FillDefs
import Laminar.SeparatorFixtures
import Laminar.CellFixtures
noncomputable section
open scoped Matrix
namespace Laminar.FillFixtures
open Laminar Laminar.SeparatorFixtures Laminar.CellFixtures

def stack6Tiles : Finset (Finset (Fin 6)) := {{0, 1, 2, 4}, {0, 1, 2, 3}, {0, 1, 3, 5}}

def stack6Splits : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 1, 3}}

end Laminar.FillFixtures
