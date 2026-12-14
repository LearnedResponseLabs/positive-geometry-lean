/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.Defs
noncomputable section
namespace Laminar.Fixtures
open Laminar

def moment6 : Config 6 3 := fun i => ![(i : ℝ), (i : ℝ) ^ 2, (i : ℝ) ^ 3]

def alternating6 : Fin 6 → Bool := fun i => (i : ℕ) % 2 == 1

def first5 : Fin 5 → Fin 6 := Fin.castSucc

def fillA : Config 6 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![-6, 9, -18], ![-26/3, 17, -18]]

def fillB : Config 6 3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![-11/57, 8/57, -4/19], ![-143/497, 40/71, -180/497]]

def colourAB : Fin 6 → Bool := ![false, true, true, false, true, false]

def fillQuads : List (Fin 4 → Fin 6) :=
  [![0, 1, 2, 5], ![0, 2, 3, 4], ![0, 2, 4, 5],
   ![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 5, 2], ![0, 1, 5, 3], ![0, 1, 5, 4],
   ![0, 2, 3, 1], ![0, 2, 3, 4], ![0, 2, 3, 5], ![0, 3, 4, 1], ![0, 3, 4, 2], ![0, 3, 4, 5],
   ![0, 4, 5, 1], ![0, 4, 5, 2], ![0, 4, 5, 3], ![1, 2, 5, 0], ![1, 2, 5, 3], ![1, 2, 5, 4],
   ![2, 3, 4, 0], ![2, 3, 4, 1], ![2, 3, 4, 5], ![2, 4, 5, 0], ![2, 4, 5, 1], ![2, 4, 5, 3]]

end Laminar.Fixtures
