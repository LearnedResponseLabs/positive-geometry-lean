/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.StackFacesCriterion
import Laminar.StackFacesSeparating
import verification.Layer3ControlFacts

noncomputable section
namespace Laminar.StackFacesControls
open Laminar Laminar.Layer2bControls Laminar.Layer3Controls
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma square_face01 : HullFaceIn square Finset.univ {0,1} := by
  refine ⟨Finset.subset_univ _, coord 1, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, square, Fin.ext_iff] at *

lemma square_face12 : HullFaceIn square Finset.univ {1,2} := by
  refine ⟨Finset.subset_univ _, AffineMap.const ℝ _ 1 - coord 0, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, square, Fin.ext_iff] at *

lemma square_face23 : HullFaceIn square Finset.univ {2,3} := by
  refine ⟨Finset.subset_univ _, AffineMap.const ℝ _ 1 - coord 1, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, square, Fin.ext_iff] at *

lemma square_face03 : HullFaceIn square Finset.univ {0,3} := by
  refine ⟨Finset.subset_univ _, coord 0, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, square, Fin.ext_iff] at *

lemma square_not_face02 : ¬ HullFaceIn square Finset.univ {0,2} := by
  rintro ⟨_, g, hz, hp⟩
  have h0 := hz 0 (by simp)
  have h2 := hz 2 (by simp)
  have h1 := hp 1 (by simp) (by decide)
  have h3 := hp 3 (by simp) (by decide)
  linarith [square_affine g]

lemma square_not_face13 : ¬ HullFaceIn square Finset.univ {1,3} := by
  rintro ⟨_, g, hz, hp⟩
  have h1 := hz 1 (by simp)
  have h3 := hz 3 (by simp)
  have h0 := hp 0 (by simp) (by decide)
  have h2 := hp 2 (by simp) (by decide)
  linarith [square_affine g]

def squareCycle (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)

instance (a b : Fin 4) : Decidable (squareCycle a b) := by unfold squareCycle; infer_instance

lemma square_graph (a b : Fin 4) : (hullGraph square).Adj a b ↔ squareCycle a b := by
  fin_cases a <;> fin_cases b <;> norm_num [hullGraph_adj_face, squareCycle, Fin.ext_iff]
  all_goals first
    | (convert square_face01 using 1 <;> decide)
    | (convert square_face12 using 1 <;> decide)
    | (convert square_face23 using 1 <;> decide)
    | (convert square_face03 using 1 <;> decide)
    | (convert square_not_face02 using 2 <;> decide)
    | (convert square_not_face13 using 2 <;> decide)


lemma square_no_reduction (S : Finset (Fin 4)) : ¬ DegreeReduces (hullGraph square) 2 S := by
  intro h
  induction h with
  | @clique S hc he =>
    have hex := (by decide +kernel : ∀ S : Finset (Fin 4), S.card = 3 →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ squareCycle a b) S hc
    obtain ⟨a, ha, b, hb, hab, hn⟩ := hex
    exact hn ((square_graph a b).mp (he a ha b hb hab))
  | delete _ _ _ ih => exact ih

theorem dimension_three_needed : GeneralPosition square ∧ ConvexPosition square ∧
    Stacking square Finset.univ {{0,1,2},{0,2,3}} ∧ ¬ StackedBoundary square ∧
    ¬ (hullGraph square).Adj 0 2 ∧
    ∃ s ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 4))), (0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s := by
  refine ⟨square_gp, stacking_convex square (by decide) square_gp square_stacking02,
    square_stacking02, square_no_reduction _, ?_, ?_⟩
  · rw [square_graph]; decide
  · exact ⟨{0,1,2}, by decide, by decide, by decide⟩

lemma line3_not_face_middle : ¬ HullFaceIn line3 Finset.univ {1} := by
  rintro ⟨_, g, hz, hp⟩
  have h1 := hz 1 (by simp)
  have h0 := hp 0 (by simp) (by decide)
  have h2 := hp 2 (by simp) (by decide)
  linarith [line3_affine g]

lemma line3_middle_hull : line3 1 ∈ convexHull ℝ
    (line3 '' (↑((Finset.univ : Finset (Fin 3)).erase 1) : Set (Fin 3))) := by
  have hh := Laminar.Layer2aControls.midpoint_mem line3 (Finset.univ.erase 1)
    (a := 0) (b := 2) (by decide) (by decide)
  convert hh using 1
  ext j; fin_cases j; norm_num [line3]

theorem separating_dimension_two_needed : GeneralPosition line3 ∧
    ({1} : Finset (Fin 3)) ⊆ Finset.univ ∧ ({1} : Finset (Fin 3)).card = 1 ∧
    ¬ HullFaceIn line3 Finset.univ {1} ∧
    (∀ u ∈ ({1} : Finset (Fin 3)), HullFaceIn line3 Finset.univ (({1} : Finset (Fin 3)).erase u)) ∧
    ¬ SeparatingIn line3 Finset.univ {1} := by
  refine ⟨line3_gp, Finset.subset_univ _, by decide, line3_not_face_middle, ?_, ?_⟩
  · intro u hu
    have he := Finset.mem_singleton.mp hu
    subst u
    simpa using hullFace_empty line3 Finset.univ
  · intro hs
    exact hs.2.2.1 1 (by simp) line3_middle_hull

def line2 : Config 2 1 := ![![0], ![1]]
def spatial2 : Config 2 3 := ![![0,0,0], ![1,2,3]]

lemma line2_gp : GeneralPosition line2 := by
  have hi : AffineIndependent ℝ line2 := affineIndependent_of_ne ℝ (by
    intro he
    have hh := congrFun he 0
    norm_num at hh)
  intro S _
  exact hi.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩

lemma spatial2_gp : GeneralPosition spatial2 := by
  have hi : AffineIndependent ℝ spatial2 := affineIndependent_of_ne ℝ (by
    intro he
    have hh := congrFun he 0
    norm_num at hh)
  intro S _
  exact hi.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩

lemma two_adj {k : ℕ} (X : Config 2 k) : (hullGraph X).Adj 0 1 := by
  rw [hullGraph_adj_face]
  refine ⟨by decide, ?_⟩
  have he : ({0,1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [he]
  exact hullFace_self X Finset.univ

theorem graph_dimension_two_needed : GeneralPosition line2 ∧ (hullGraph line2).Adj 0 1 ∧
    ¬ ∃ F : Finset (Fin 2), SupportingIn line2 Finset.univ F ∧ (0 : Fin 2) ∈ F ∧ (1 : Fin 2) ∈ F := by
  refine ⟨line2_gp, two_adj line2, ?_⟩
  rintro ⟨F, hF, h0, h1⟩
  have hh := Finset.card_le_card (show ({0,1} : Finset (Fin 2)) ⊆ F by
    simp [Finset.insert_subset_iff, h0, h1])
  rw [hF.2.1] at hh
  norm_num at hh

theorem graph_label_count_needed : GeneralPosition spatial2 ∧ (hullGraph spatial2).Adj 0 1 ∧
    ¬ ∃ F : Finset (Fin 2), SupportingIn spatial2 Finset.univ F ∧ (0 : Fin 2) ∈ F ∧ (1 : Fin 2) ∈ F := by
  refine ⟨spatial2_gp, two_adj spatial2, ?_⟩
  rintro ⟨F, hF, _, _⟩
  have hh := Finset.card_le_univ F
  rw [hF.2.1] at hh
  norm_num at hh

def interior4 : Config 4 2 := ![![0,0], ![4,0], ![0,4], ![1,1]]
def interior4Q : Fin 4 → Fin 2 → ℚ := ![![0,0], ![4,0], ![0,4], ![1,1]]
def triangle3 : Config 3 2 := ![![0,0], ![4,0], ![0,4]]
def triangle3Q : Fin 3 → Fin 2 → ℚ := ![![0,0], ![4,0], ![0,4]]

lemma interior4_gp : GeneralPosition interior4 := by
  have hm : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      Laminar.Layer2aControls.rationalOrient2 interior4Q ![a,b,c] ≠ 0 := by decide +kernel
  convert Laminar.Layer2aControls.gp_of_rational2 (by decide) interior4Q hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [interior4, interior4Q]

lemma triangle3_gp : GeneralPosition triangle3 := by
  have hm : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      Laminar.Layer2aControls.rationalOrient2 triangle3Q ![a,b,c] ≠ 0 := by decide +kernel
  convert Laminar.Layer2aControls.gp_of_rational2 (by decide) triangle3Q hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [triangle3, triangle3Q]

lemma interior4_affine (g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :
    4 * g (interior4 3) = 2 * g (interior4 0) + g (interior4 1) + g (interior4 2) := by
  have h1 := affine_combo g (interior4 1) (interior4 2) (1/2) (1/2) (by norm_num)
  have h2 := affine_combo g (interior4 0) ((1/2 : ℝ) • interior4 1 + (1/2 : ℝ) • interior4 2)
    (1/2) (1/2) (by norm_num)
  have he : (1/2 : ℝ) • interior4 0 + (1/2 : ℝ) •
      ((1/2 : ℝ) • interior4 1 + (1/2 : ℝ) • interior4 2) = interior4 3 := by
    ext j; fin_cases j <;> norm_num [interior4]
  rw [he] at h2
  linarith

lemma interior4_face01 : HullFaceIn interior4 Finset.univ {0,1} := by
  refine ⟨Finset.subset_univ _, coord 1, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, interior4, Fin.ext_iff] at *

lemma interior4_face02 : HullFaceIn interior4 Finset.univ {0,2} := by
  refine ⟨Finset.subset_univ _, coord 0, ?_, ?_⟩
  all_goals intro i hi; fin_cases i <;> norm_num [coord, interior4, Fin.ext_iff] at *

lemma interior4_not_face03 : ¬ HullFaceIn interior4 Finset.univ {0,3} := by
  rintro ⟨_, g, hz, hp⟩
  have h0 := hz 0 (by simp)
  have h3 := hz 3 (by simp)
  have h1 := hp 1 (by simp) (by decide)
  have h2 := hp 2 (by simp) (by decide)
  linarith [interior4_affine g]

lemma interior4_neighbours (w : Fin 4) : w ∈ ({1,2} : Finset (Fin 4)) ↔
    w ∈ (Finset.univ : Finset (Fin 4)) ∧ w ≠ 0 ∧ HullFaceIn interior4 Finset.univ {0,w} := by
  fin_cases w <;> norm_num [Fin.ext_iff]
  · convert interior4_face01 using 1 <;> decide
  · convert interior4_face02 using 1 <;> decide
  · convert interior4_not_face03 using 2 <;> decide

lemma interior4_not_beyond : ¬ BeyondOnly interior4 ((Finset.univ : Finset (Fin 4)).erase 0) {1,2} 0 := by
  intro h
  let g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 4 - coord 0 - coord 1
  have hh := h.2.1 g (by
    intro i hi; fin_cases i <;> norm_num [g, coord, interior4, Fin.ext_iff] at *) (by
    intro i hi hn; fin_cases i <;> norm_num [g, coord, interior4, Fin.ext_iff] at *)
  norm_num [g, coord, interior4] at hh

lemma interior4_not_convex : ¬ ConvexPosition interior4 := by
  intro hc
  apply hc 3
  have h0 : interior4 0 ∈ convexHull ℝ (interior4 '' {j | j ≠ (3 : Fin 4)}) :=
    subset_convexHull ℝ _ ⟨0, by decide, rfl⟩
  have h1 : interior4 1 ∈ convexHull ℝ (interior4 '' {j | j ≠ (3 : Fin 4)}) :=
    subset_convexHull ℝ _ ⟨1, by decide, rfl⟩
  have h2 : interior4 2 ∈ convexHull ℝ (interior4 '' {j | j ≠ (3 : Fin 4)}) :=
    subset_convexHull ℝ _ ⟨2, by decide, rfl⟩
  have hm := (convex_convexHull ℝ _) h1 h2 (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have hh := (convex_convexHull ℝ _) h0 hm (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  convert hh using 1
  ext j; fin_cases j <;> norm_num [interior4]

theorem cap_convex_position_needed : GeneralPosition interior4 ∧
    (0 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) ∧
    2 + 2 ≤ (Finset.univ : Finset (Fin 4)).card ∧ ({1,2} : Finset (Fin 4)).card = 2 ∧
    (∀ w, w ∈ ({1,2} : Finset (Fin 4)) ↔ w ∈ (Finset.univ : Finset (Fin 4)) ∧ w ≠ 0 ∧
      HullFaceIn interior4 Finset.univ {0,w}) ∧
    ¬ ConvexPosition interior4 ∧ ¬ BeyondOnly interior4 ((Finset.univ : Finset (Fin 4)).erase 0) {1,2} 0 :=
  ⟨interior4_gp, by decide, by decide, by decide, interior4_neighbours, interior4_not_convex, interior4_not_beyond⟩

lemma triangle3_vertices (a : Fin 3) :
    triangle3 a ∉ convexHull ℝ (triangle3 '' (↑((Finset.univ : Finset (Fin 3)).erase a) : Set (Fin 3))) := by
  exact gp_not_mem_small_hull triangle3 triangle3_gp (by simp) (by simp)

lemma triangle3_neighbours (w : Fin 3) : w ∈ ({1,2} : Finset (Fin 3)) ↔
    w ∈ (Finset.univ : Finset (Fin 3)) ∧ w ≠ 0 ∧ HullFaceIn triangle3 Finset.univ {0,w} := by
  have hf : HullFaceIn triangle3 Finset.univ {0,w} :=
    hullFace_small triangle3 triangle3_gp (by decide) (Finset.subset_univ _)
  fin_cases w <;> norm_num [Fin.ext_iff]
  all_goals convert hf using 1 <;> decide

lemma triangle3_not_beyond : ¬ BeyondOnly triangle3 ((Finset.univ : Finset (Fin 3)).erase 0) {1,2} 0 := by
  intro h
  have hh := h.2.1 0 (by simp) (by
    intro i hi hn
    fin_cases i <;> norm_num [Fin.ext_iff] at *)
  exact (lt_irrefl 0) hh

theorem cap_size_needed : GeneralPosition triangle3 ∧
    (0 : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) ∧
    (Finset.univ : Finset (Fin 3)).card = 2 + 1 ∧
    (∀ a ∈ (Finset.univ : Finset (Fin 3)),
      triangle3 a ∉ convexHull ℝ (triangle3 '' (↑((Finset.univ : Finset (Fin 3)).erase a) : Set (Fin 3)))) ∧
    (∀ w, w ∈ ({1,2} : Finset (Fin 3)) ↔ w ∈ (Finset.univ : Finset (Fin 3)) ∧ w ≠ 0 ∧
      HullFaceIn triangle3 Finset.univ {0,w}) ∧ ({1,2} : Finset (Fin 3)).card = 2 ∧
    ¬ BeyondOnly triangle3 ((Finset.univ : Finset (Fin 3)).erase 0) {1,2} 0 :=
  ⟨triangle3_gp, by decide, by decide, fun a _ => triangle3_vertices a,
    triangle3_neighbours, by decide, triangle3_not_beyond⟩

end Laminar.StackFacesControls
