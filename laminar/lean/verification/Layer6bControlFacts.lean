/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.DiskTree
import Laminar.DiskQuad
import Laminar.Geometry
import Laminar.FixtureProofs

noncomputable section
open scoped Matrix
namespace Laminar.DiskControls
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def unitTet : Config 4 3 := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]
def square : Config 4 3 := ![![0,0,0], ![1,0,0], ![1,1,0], ![0,1,0]]
def oneTrue (i : Fin 4) : Bool := decide (i = 0)
def twoTrue (i : Fin 4) : Bool := decide (i = 0 ∨ i = 1)

lemma c1_gp : GeneralPosition unitTet := by
  have hi : AffineIndependent ℝ unitTet := (affineIndependent_iff_homog_det _).mpr (by
    change orient unitTet id ≠ 0
    norm_num [Fixtures.orient_three, unitTet, Matrix.cons_val_two, Matrix.cons_val_three])
  intro S hS
  exact hi.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩

lemma c1_midpoints : mixedMidpoints unitTet Finset.univ oneTrue =
    {![1/2,0,0], ![0,1/2,0], ![0,0,1/2]} := by
  ext q
  simp [mixedMidpoints, unitTet, oneTrue, Fin.exists_fin_succ, midpoint_eq_smul_add]

lemma c1_three : (mixedMidpoints unitTet Finset.univ oneTrue).ncard = 3 := by
  rw [c1_midpoints]
  norm_num [Set.ncard_insert_of_notMem, Set.mem_insert_iff, funext_iff, Fin.forall_fin_succ]

lemma c2_balanced : (Finset.univ.filter fun i => twoTrue i = true).card = 2 := by decide

lemma c2_not_gp : ¬ GeneralPosition square := by
  intro h
  have hh := (generalPosition_iff_orient_ne_zero (by decide : 4 ≤ 4) square).mp h id Function.injective_id
  norm_num [Fixtures.orient_three, square, Matrix.cons_val_two, Matrix.cons_val_three] at hh

lemma c2_midpoints : mixedMidpoints square Finset.univ twoTrue =
    {![1/2,1/2,0], ![0,1/2,0], ![1,1/2,0]} := by
  ext q
  simp [mixedMidpoints, square, twoTrue, Fin.exists_fin_succ, midpoint_eq_smul_add]
  norm_num at *
  tauto

lemma c2_three : (mixedMidpoints square Finset.univ twoTrue).ncard = 3 := by
  rw [c2_midpoints]
  norm_num [Set.ncard_insert_of_notMem, Set.mem_insert_iff, funext_iff, Fin.forall_fin_succ]

def octaTiles : Finset (Finset (Fin 6)) :=
  {{0,5,1,2}, {0,5,2,3}, {0,5,3,4}, {0,5,4,1}}

lemma c4_internal_edge : {0,5,1,2} ∈ octaTiles ∧
    ¬ ∃ F ∈ boundaryFaces octaTiles, (0 : Fin 6) ∈ F ∧ (5 : Fin 6) ∈ F := by
  simp only [boundaryFaces, Set.mem_setOf_eq, ExistsUnique]
  decide

lemma c5_wrong_card : octaTiles.card = 4 ∧ octaTiles.card ≠ 6 - 3 := by decide

lemma c5_not_tree : ¬ (tileGraph octaTiles).IsTree := by
  letI : DecidableRel (tileGraph octaTiles).Adj := by
    unfold tileGraph
    infer_instance
  intro ht
  have hh := ht.card_edgeFinset
  have he : (tileGraph octaTiles).edgeFinset.card = 4 := by decide
  have hv : Fintype.card octaTiles = 4 := by decide
  omega

def twoTiles : Finset (Finset (Fin 5)) := {{0,1,2,3}, {1,2,3,4}}
def badColour (i : Fin 5) : Bool := decide (i = 0)

lemma c6_stack : TetStack Finset.univ twoTiles := by
  have h : TetStack ({0,1,2,3} : Finset (Fin 5)) {{0,1,2,3}} := .tile (by decide)
  have hs := TetStack.stack (p := (4 : Fin 5)) (F := {1,2,3}) h (by decide) (by decide)
    (by simp only [ExistsUnique]; decide)
  convert hs using 1 <;> decide

lemma c6_face : ({1,2,4} : Finset (Fin 5)) ∈ boundaryFaces twoTiles := by
  simp only [boundaryFaces, Set.mem_setOf_eq, ExistsUnique]
  decide

lemma c6_no_mixed : {e | e ∈ mixedEdges twoTiles badColour ∧ e ⊆ ({1,2,4} : Finset (Fin 5))} = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, Set.mem_setOf_eq, mixedEdges]
  revert e
  decide

lemma c6_wrong_count : {e | e ∈ mixedEdges twoTiles badColour ∧ e ⊆ ({1,2,4} : Finset (Fin 5))}.ncard = 0 := by
  rw [c6_no_mixed]
  simp

lemma c9_zero_det (i j l : Fin 4) : (homog ![square i, square j, square l, square 0]).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4)
  intro r
  have hz (a : Fin 4) : square a 2 = 0 := by fin_cases a <;> rfl
  fin_cases r
  · exact hz i
  · exact hz j
  · exact hz l
  · exact hz 0

end Laminar.DiskControls
