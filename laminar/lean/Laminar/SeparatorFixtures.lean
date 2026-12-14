/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionFixtures
noncomputable section
open scoped Matrix
namespace Laminar.SeparatorFixtures
open Laminar Laminar.BisectionFixtures

def stack6 : Config 6 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, -1], ![1/5, -1/20, 1/2]]

end Laminar.SeparatorFixtures
