/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FrozenTetracapsCuts
import Laminar.FrozenFixtureAssembly
noncomputable section
namespace Laminar.FrozenFixtures
open Laminar
set_option maxRecDepth 65536
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

lemma tetraCaps_inner : tetraCaps 4 ∈ convexHull ℝ
    (tetraCaps '' (↑({0,1,2,3} : Finset (Fin 8)) : Set (Fin 8))) := by
  apply mem_convexHull_of_exists_fintype ![(2/5 : ℝ), 1/5, 1/5, 1/5]
    ![tetraCaps 0, tetraCaps 1, tetraCaps 2, tetraCaps 3]
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro i; fin_cases i
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, tetraCaps]

lemma tetraCaps_core_terminal : Terminal tetraCaps {0,1,2,3,4} {{1,2,3},{0,2,3},{0,1,3}} := by
  have hh := frozen_terminal_of_three tetraCaps (T := {0,1,2,3}) (A := {4})
    (inh := {{1,2,3},{0,2,3},{0,1,3}}) (by decide)
    (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; exact tetraCaps_inner)
    (by
      intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;> constructor <;> decide) (by decide)
  have he : ({0,1,2,3} ∪ {4} : Finset (Fin 8)) = {0,1,2,3,4} := by decide
  rwa [he] at hh

theorem tetraCaps_fill :
    Tiling tetraCaps Finset.univ ∅ tetraCapsTiles tetraCapsSplits ∧ Fills tetraCaps Finset.univ tetraCapsTiles := by
  have h5 := frozen_attach_cap tetraCaps tetraCaps5_split tetraCaps5_children.1
    tetraCaps5_children.2.1 tetraCaps5_children.2.2 tetraCaps5_section (by decide)
    (Tiling.leaf tetraCaps_core_terminal) (fills_leaf tetraCaps {0,1,2,3,4})
  have h6 := frozen_attach_cap tetraCaps tetraCaps6_split tetraCaps6_children.1
    tetraCaps6_children.2.1 tetraCaps6_children.2.2 tetraCaps6_section (by decide) h5.1 h5.2
  have h7 := frozen_attach_cap tetraCaps tetraCaps7_split tetraCaps7_children.1
    tetraCaps7_children.2.1 tetraCaps7_children.2.2 tetraCaps7_section (by decide) h6.1 h6.2
  have hc : ({0,1,2,3,4,5,6,7} : Finset (Fin 8)) = Finset.univ := by decide +kernel
  have ht : ({{0,1,2,3,4}} ∪ {{1,2,3,5}} ∪ {{0,2,3,6}} ∪ {{0,1,3,7}} : Finset (Finset (Fin 8))) = tetraCapsTiles := by decide +kernel
  have hs : (insert {0,1,3} (insert {0,2,3} (insert {1,2,3} ∅)) : Finset (Finset (Fin 8))) = tetraCapsSplits := by decide +kernel
  simpa only [hc, ht, hs] using h7

end Laminar.FrozenFixtures
