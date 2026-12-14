/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionDefs
noncomputable section
namespace Laminar.BisectionFixtures
open Laminar

def bipyramid : Config 5 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, -1]]

def octo : Config 8 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, 1/5], ![1/2, 2/3, 1/3], ![-1/2, 1/5, 1/3],
    ![1/3, -1/2, 1/5]]

def octoCell : Finset (Fin 8) := {0, 1, 2, 3, 4}

def octoInh : Finset (Finset (Fin 8)) := {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

end Laminar.BisectionFixtures
