/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionFixtureProofs
noncomputable section
namespace Laminar.BisectionFixtures
open Laminar
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def xForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (0 : Fin 3)).toAffineMap
def yForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (1 : Fin 3)).toAffineMap
def roofForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ 1 - xForm - yForm - (LinearMap.proj (2 : Fin 3)).toAffineMap

@[simp] lemma xForm_apply (y : Fin 3 → ℝ) : xForm y = y 0 := rfl
@[simp] lemma yForm_apply (y : Fin 3 → ℝ) : yForm y = y 1 := rfl
@[simp] lemma roofForm_apply (y : Fin 3 → ℝ) : roofForm y = 1 - y 0 - y 1 - y 2 := rfl

def octoStage1 : Finset (Fin 8) := {0,1,2,3,4,6,7}
def octoStage2 : Finset (Fin 8) := {0,1,2,3,4,7}

lemma octo_split1 : SplitWitness octo Finset.univ ∅ {1,2,3} roofForm := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨0, by decide, ?_⟩, ⟨5, by decide, ?_⟩, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [Fin.ext_iff, octo] at *
  · norm_num [octo, Matrix.cons_val_succ]
  · norm_num [octo, Matrix.cons_val_succ]
  · intro F hF; simp at hF

lemma octo_child1 : childPts octo Finset.univ {1,2,3} roofForm = octoStage1 := by
  ext i; fin_cases i <;> norm_num [childPts, octo, octoStage1, Fin.ext_iff]

lemma octo_inh1 : childInh octo Finset.univ ∅ {1,2,3} roofForm = {{1,2,3}} := by
  simp [childInh]

lemma octo_split2 : SplitWitness octo octoStage1 {{1,2,3}} {0,2,3} xForm := by
  refine ⟨by decide, by decide, ?_, ⟨1, by decide, ?_⟩, ⟨6, by decide, ?_⟩, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [Fin.ext_iff, octo] at *
  · norm_num [octo, Matrix.cons_val_succ]
  · change (-1 : ℝ)/2 < 0; norm_num
  · intro F hF
    obtain rfl := Finset.mem_singleton.mp hF
    apply affine_nonzero_on_facet octo {1,2,3} xForm (a := 1)
    · intro i hi
      fin_cases i <;> norm_num [Fin.ext_iff, octo] at *
    · simp
    · norm_num [octo, Matrix.cons_val_succ]

lemma octo_child2 : childPts octo octoStage1 {0,2,3} xForm = octoStage2 := by
  ext i; fin_cases i <;>
    simp only [childPts, Finset.mem_union, Finset.mem_filter, octoStage1, octoStage2,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, xForm_apply, octo] <;> norm_num

lemma octo_inh2 : childInh octo octoStage1 {{1,2,3}} {0,2,3} xForm = {{0,2,3},{1,2,3}} := by
  rw [childInh, octo_child2]
  decide

lemma octo_split3 : SplitWitness octo octoStage2 {{0,2,3},{1,2,3}} {0,1,3} yForm := by
  refine ⟨by decide, by decide, ?_, ⟨2, by decide, ?_⟩, ⟨7, by decide, ?_⟩, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [Fin.ext_iff, octo] at *
  · norm_num [octo, Matrix.cons_val_succ]
  · change (-1 : ℝ)/2 < 0; norm_num
  · intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    all_goals apply affine_nonzero_on_facet octo _ yForm (a := 2)
    all_goals first
      | (intro i hi; fin_cases i <;> norm_num [Fin.ext_iff, octo] at *)
      | exact (by decide : (2 : Fin 8) ∈ {0,2,3})
      | exact (by decide : (2 : Fin 8) ∈ {1,2,3})
      | norm_num [octo, Matrix.cons_val_succ]

lemma octo_child3 : childPts octo octoStage2 {0,1,3} yForm = octoCell := by
  ext i; fin_cases i <;>
    simp only [childPts, Finset.mem_union, Finset.mem_filter, octoStage2, octoCell,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, yForm_apply, octo] <;> norm_num

lemma octo_inh3 : childInh octo octoStage2 {{0,2,3},{1,2,3}} {0,1,3} yForm = octoInh := by
  rw [childInh, octo_child3]
  decide

theorem octo_reached : Reached octo octoCell octoInh := by
  have h1 := Reached.split (Reached.root (X := octo)) octo_split1
  rw [octo_child1, octo_inh1] at h1
  have h2 := Reached.split h1 octo_split2
  rw [octo_child2, octo_inh2] at h2
  have h3 := Reached.split h2 octo_split3
  rwa [octo_child3, octo_inh3] at h3

lemma octoCell_card : octoCell.card = 3+2 := by decide

lemma octoCell_order : octoCell.orderEmbOfFin octoCell_card =
    (Fin.castLEOrderEmb (by decide : 5 ≤ 8)) := by
  symm
  apply Finset.orderEmbOfFin_unique'
  decide

lemma octo_cellConfig : cellConfig octo octoCell octoCell_card = CellFixtures.tetraPlus := by
  unfold cellConfig
  rw [octoCell_order]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [octo, CellFixtures.tetraPlus, Fin.castLE]

lemma octo_cellInh : cellInh octoCell octoCell_card octoInh = {{0,1,3},{0,2,3},{1,2,3}} := by
  unfold cellInh
  rw [octoCell_order]
  decide

theorem octo_terminal : Terminal octo octoCell octoInh := by
  rw [reached_terminal_iff octo octo_gp octo_reached octoCell_card,
    octo_cellConfig, octo_cellInh, CellFixtures.tetraPlus_sides.1, CellFixtures.tetraPlus_sides.2]
  decide
end Laminar.BisectionFixtures
