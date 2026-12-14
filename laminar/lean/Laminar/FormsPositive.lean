/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsTiles
import Laminar.PositiveGeometry
noncomputable section
open scoped Matrix
open Finset
namespace Laminar

lemma forms_five_families (X : Config 5 3) (x : Fin 3 → ℝ) :
    unionForm X (positiveTiles 1) x =
      simplexForm (X ∘ (1 : Fin 5).succAbove) x + simplexForm (X ∘ (3 : Fin 5).succAbove) x ∧
    unionForm X {{1, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 3}} x =
      simplexForm (X ∘ (0 : Fin 5).succAbove) x + simplexForm (X ∘ (2 : Fin 5).succAbove) x +
        simplexForm (X ∘ (4 : Fin 5).succAbove) x := by
  have hp : positiveTiles 1 = {{0,1,2,4}, {0,2,3,4}} := by decide
  have e0 : (Finset.univ.erase (0 : Fin 5)) = {1,2,3,4} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 5)) = {0,2,3,4} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 5)) = {0,1,3,4} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 5)) = {0,1,2,4} := by decide
  have e4 : (Finset.univ.erase (4 : Fin 5)) = {0,1,2,3} := by decide
  have h13 : ({0,1,2,4} : Finset (Fin 5)) ≠ {0,2,3,4} := by decide
  have h02 : ({1,2,3,4} : Finset (Fin 5)) ≠ {0,1,3,4} := by decide
  have h04 : ({1,2,3,4} : Finset (Fin 5)) ≠ {0,1,2,3} := by decide
  have h24 : ({0,1,3,4} : Finset (Fin 5)) ≠ {0,1,2,3} := by decide
  simp_rw [← forms_tile_erase, e0, e1, e2, e3, e4]
  simp [unionForm, hp, h13, h02, h04, h24, add_comm, add_left_comm, add_assoc]

theorem positive_five_flip (X : Config 5 3) (hpos : AllPositive X) (x : Fin 3 → ℝ) (hx : Generic X x) :
    unionForm X (positiveTiles 1) x = unionForm X {{1, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 3}} x := by
  have ho (j : Fin 5) : 0 < orient X j.succAbove := hpos _ (Fin.strictMono_succAbove j)
  have ho0 : 0 < orient X Fin.succ := ho 0
  have hp : posSide X = {0,2,4} := by
    ext j
    simp only [posSide, Finset.mem_filter, Finset.mem_univ, true_and, cellCircuit, circuitCoeff, Function.id_comp]
    fin_cases j <;> norm_num [Finset.mem_filter, Set.mem_setOf_eq, ho, (ho _).not_gt, Fin.ext_iff]
  have hn : negSide X = {1,3} := by
    have he : (fun j : Fin 5 => cellCircuit X j < 0) = (fun j => j = 1 ∨ j = 3) := by
      funext j
      apply propext
      simp only [cellCircuit, circuitCoeff, Function.id_comp]
      fin_cases j <;> norm_num [ho0, ho0.not_gt, ho, (ho _).not_gt, Fin.ext_iff]
    unfold negSide
    simp only [he]
    decide
  have hf := circuit_flip X (allPositive_gp X (by decide) hpos) x hx
  rw [hp, hn] at hf
  norm_num [Finset.sum_insert, Fin.ext_iff] at hf
  rw [(forms_five_families X x).1, (forms_five_families X x).2]
  simpa only [Fin.succAbove_zero, add_assoc] using hf.symm
end Laminar
