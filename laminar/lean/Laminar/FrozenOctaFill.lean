/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenOcta4Cuts
import Laminar.FrozenOctaTerminal
import Laminar.FrozenFixtureAssembly
noncomputable section
namespace Laminar.FrozenFixtures
open Laminar

theorem octa4_fill :
    Tiling octa4 Finset.univ ∅ (insert octaCore octa4Caps) octa4Splits ∧
      Fills octa4 Finset.univ (insert octaCore octa4Caps) := by
  have h6 := frozen_attach_cap octa4 octa46_split octa46_children.1
    octa46_children.2.1 octa46_children.2.2 octa46_section (by decide)
    (Tiling.leaf octa4_core_terminal) (fills_leaf octa4 octaCore)
  have h7 := frozen_attach_cap octa4 octa47_split octa47_children.1
    octa47_children.2.1 octa47_children.2.2 octa47_section (by decide) h6.1 h6.2
  have h8 := frozen_attach_cap octa4 octa48_split octa48_children.1
    octa48_children.2.1 octa48_children.2.2 octa48_section (by decide) h7.1 h7.2
  have h9 := frozen_attach_cap octa4 octa49_split octa49_children.1
    octa49_children.2.1 octa49_children.2.2 octa49_section (by decide) h8.1 h8.2
  have hc : ({0,1,2,3,4,5,6,7,8,9} : Finset (Fin 10)) = Finset.univ := by decide +kernel
  have ht : ({{0,1,2,3,4,5}} ∪ {{0,2,4,6}} ∪ {{0,3,5,7}} ∪ {{1,2,5,8}} ∪ {{1,3,4,9}} : Finset (Finset (Fin 10))) = insert octaCore octa4Caps := by decide +kernel
  have hs : (insert {1,3,4} (insert {1,2,5} (insert {0,3,5} (insert {0,2,4} ∅))) : Finset (Finset (Fin 10))) = octa4Splits := by decide +kernel
  simpa only [hc, ht, hs] using h9

end Laminar.FrozenFixtures
