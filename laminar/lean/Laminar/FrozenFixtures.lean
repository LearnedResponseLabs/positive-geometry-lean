/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenDefs

noncomputable section
open scoped Matrix

namespace Laminar.FrozenFixtures
open Laminar

/-- Layer 1's `tetraPlus` (the unit tetrahedron `0123` with the point `4` inside) with caps `5`, `6`, `7` stacked on
the facets `123`, `023`, `013`; only the facet `012` of the tetrahedron stays on the hull. -/
def tetraCaps : Config 8 3 :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, 1/5], ![2/5, 1/3, 2/7], ![-1/5, 2/7, 1/3],
    ![1/4, -1/5, 2/7]]

def tetraCapsTiles : Finset (Finset (Fin 8)) := {{0, 1, 2, 3, 4}, {1, 2, 3, 5}, {0, 2, 3, 6}, {0, 1, 3, 7}}

def tetraCapsSplits : Finset (Finset (Fin 8)) := {{1, 2, 3}, {0, 2, 3}, {0, 1, 3}}

/-- An octahedron in general position (labels `0`-`5`, antipodal pairs `{0, 1}`, `{2, 3}`, `{4, 5}`), capped on the
four facets `024`, `035`, `125`, `134` of one parity class by `6`, `7`, `8`, `9`, in that order. -/
def octa4 : Config 10 3 :=
  ![![8, -2, 0], ![-8, 1, 0], ![1, 10, -2], ![1, -10, -1], ![2, -2, 11], ![-2, -1, -10], ![3, 3, 3], ![3, -5, -4],
    ![-5, 3, -5], ![-2, -3, 4]]

def octaCore : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}

def octa4Caps : Finset (Finset (Fin 10)) := {{0, 2, 4, 6}, {0, 3, 5, 7}, {1, 2, 5, 8}, {1, 3, 4, 9}}

def octa4Splits : Finset (Finset (Fin 10)) := {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}}

end Laminar.FrozenFixtures

