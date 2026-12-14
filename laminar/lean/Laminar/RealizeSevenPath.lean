/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.RealizeVectors
import Laminar.RealizeSevenPathData

noncomputable section
open Classical
namespace Laminar
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
@[simp] lemma realizePath7_point0 : realizePath7 0 = ![(0),(0),(0)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point1 : realizePath7 1 = ![(1),(0),(0)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point2 : realizePath7 2 = ![(0),(1),(0)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point3 : realizePath7 3 = ![(0),(0),(1)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point4 : realizePath7 4 = ![(1/3),(-1/16),(4/9)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point5 : realizePath7 5 = ![(41/144),(19/48),(73/144)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

@[simp] lemma realizePath7_point6 : realizePath7 6 = ![(13/27),(-1/18),(4015/20736)] := by
  ext j; fin_cases j <;> norm_num [realizePath7, realizePath7Q, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, realize_cons_val_five, realize_cons_val_six, Matrix.vecHead, Matrix.vecTail]

lemma realizePath7_affine4 (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :
    g (realizePath7 4) = (41/144) * g (realizePath7 0) + (1/3) * g (realizePath7 1) + (-1/16) * g (realizePath7 2) + (4/9) * g (realizePath7 3) := by
  have hh := affine_value3 g (realizePath7 4)
  norm_num [realizePath7_point0, realizePath7_point1, realizePath7_point2, realizePath7_point3, realizePath7_point4, realizePath7_point5, realizePath7_point6, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh ⊢
  exact hh

lemma realizePath7_affine5 (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :
    g (realizePath7 5) = (-3/16) * g (realizePath7 0) + (41/144) * g (realizePath7 1) + (19/48) * g (realizePath7 2) + (73/144) * g (realizePath7 3) := by
  have hh := affine_value3 g (realizePath7 5)
  norm_num [realizePath7_point0, realizePath7_point1, realizePath7_point2, realizePath7_point3, realizePath7_point4, realizePath7_point5, realizePath7_point6, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh ⊢
  exact hh

lemma realizePath7_affine6 (g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) :
    g (realizePath7 6) = (7889/20736) * g (realizePath7 0) + (13/27) * g (realizePath7 1) + (-1/18) * g (realizePath7 2) + (4015/20736) * g (realizePath7 3) := by
  have hh := affine_value3 g (realizePath7 6)
  norm_num [realizePath7_point0, realizePath7_point1, realizePath7_point2, realizePath7_point3, realizePath7_point4, realizePath7_point5, realizePath7_point6, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh ⊢
  exact hh

lemma realizePath7_realizes : Realizes realizePath7 realizePath7Tiles := by
  refine ⟨realizePath7_gp, ?_⟩
  have s0 : Stacking realizePath7 {0,1,2,3} {{0,1,2,3}} := Stacking.simplex (by decide)
  have b0 : BeyondOnly realizePath7 {0,1,2,3} {0,1,3} 4 := by
    refine ⟨(stacking_facets realizePath7 realizePath7_gp s0 {0,1,3}).mpr ⟨by decide, by unfold ExistsUnique; decide +kernel⟩, ?_, ?_⟩
    · intro g hz hpos
      have h0 := hz 0 (by decide)
      have h1 := hz 1 (by decide)
      have h2 := hpos 2 (by decide) (by decide)
      have h3 := hz 3 (by decide)
      have v4 := realizePath7_affine4 g
      linarith
    · intro G hG hne g hz hpos
      have hcases : G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,2,3} ∨ G = {1,2,3} :=
        (by decide +kernel : ∀ G : Finset (Fin 7), G ⊆ {0,1,2,3} → G.card = 3 → G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,2,3} ∨ G = {1,2,3}) G hG.1 hG.2.1
      rcases hcases with rfl | rfl | rfl | rfl
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        linarith
      · exact (hne rfl).elim
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have v4 := realizePath7_affine4 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have v4 := realizePath7_affine4 g
        linarith
  have s1 : Stacking realizePath7 {0,1,2,3,4} {{0,1,3,4},{0,1,2,3}} := by
    convert Stacking.stack s0 (p := (4 : Fin 7)) (by decide) b0 using 1 <;> decide +kernel
  have b1 : BeyondOnly realizePath7 {0,1,2,3,4} {1,2,3} 5 := by
    refine ⟨(stacking_facets realizePath7 realizePath7_gp s1 {1,2,3}).mpr ⟨by decide, by unfold ExistsUnique; decide +kernel⟩, ?_, ?_⟩
    · intro g hz hpos
      have h0 := hpos 0 (by decide) (by decide)
      have h1 := hz 1 (by decide)
      have h2 := hz 2 (by decide)
      have h3 := hz 3 (by decide)
      have h4 := hpos 4 (by decide) (by decide)
      have v4 := realizePath7_affine4 g
      have v5 := realizePath7_affine5 g
      linarith
    · intro G hG hne g hz hpos
      have hcases : G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,3,4} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,3,4} ∨ G = {2,3,4} :=
        (by decide +kernel : ∀ G : Finset (Fin 7), G ⊆ {0,1,2,3,4} → G.card = 3 → G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,3,4} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,3,4} ∨ G = {2,3,4}) G hG.1 hG.2.1
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · exact (hne rfl).elim
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        linarith
  have s2 : Stacking realizePath7 {0,1,2,3,4,5} {{1,2,3,5},{0,1,3,4},{0,1,2,3}} := by
    convert Stacking.stack s1 (p := (5 : Fin 7)) (by decide) b1 using 1 <;> decide +kernel
  have b2 : BeyondOnly realizePath7 {0,1,2,3,4,5} {0,1,4} 6 := by
    refine ⟨(stacking_facets realizePath7 realizePath7_gp s2 {0,1,4}).mpr ⟨by decide, by unfold ExistsUnique; decide +kernel⟩, ?_, ?_⟩
    · intro g hz hpos
      have h0 := hz 0 (by decide)
      have h1 := hz 1 (by decide)
      have h2 := hpos 2 (by decide) (by decide)
      have h3 := hpos 3 (by decide) (by decide)
      have h4 := hz 4 (by decide)
      have h5 := hpos 5 (by decide) (by decide)
      have v4 := realizePath7_affine4 g
      have v5 := realizePath7_affine5 g
      have v6 := realizePath7_affine6 g
      linarith
    · intro G hG hne g hz hpos
      have hcases : G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,1,5} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,2,5} ∨ G = {0,3,4} ∨ G = {0,3,5} ∨ G = {0,4,5} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,2,5} ∨ G = {1,3,4} ∨ G = {1,3,5} ∨ G = {1,4,5} ∨ G = {2,3,4} ∨ G = {2,3,5} ∨ G = {2,4,5} ∨ G = {3,4,5} :=
        (by decide +kernel : ∀ G : Finset (Fin 7), G ⊆ {0,1,2,3,4,5} → G.card = 3 → G = {0,1,2} ∨ G = {0,1,3} ∨ G = {0,1,4} ∨ G = {0,1,5} ∨ G = {0,2,3} ∨ G = {0,2,4} ∨ G = {0,2,5} ∨ G = {0,3,4} ∨ G = {0,3,5} ∨ G = {0,4,5} ∨ G = {1,2,3} ∨ G = {1,2,4} ∨ G = {1,2,5} ∨ G = {1,3,4} ∨ G = {1,3,5} ∨ G = {1,4,5} ∨ G = {2,3,4} ∨ G = {2,3,5} ∨ G = {2,4,5} ∨ G = {3,4,5}) G hG.1 hG.2.1
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · exact (hne rfl).elim
      · have h0 := hz 0 (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hz 0 (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hz 1 (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hpos 5 (by decide) (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hpos 4 (by decide) (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hz 2 (by decide)
        have h3 := hpos 3 (by decide) (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
      · have h0 := hpos 0 (by decide) (by decide)
        have h1 := hpos 1 (by decide) (by decide)
        have h2 := hpos 2 (by decide) (by decide)
        have h3 := hz 3 (by decide)
        have h4 := hz 4 (by decide)
        have h5 := hz 5 (by decide)
        have v4 := realizePath7_affine4 g
        have v5 := realizePath7_affine5 g
        have v6 := realizePath7_affine6 g
        linarith
  have s3 : Stacking realizePath7 {0,1,2,3,4,5,6} {{0,1,4,6},{1,2,3,5},{0,1,3,4},{0,1,2,3}} := by
    convert Stacking.stack s2 (p := (6 : Fin 7)) (by decide) b2 using 1 <;> decide +kernel
  convert s3 using 1 <;> decide +kernel

lemma realizePath7_block0 : ¬ Separable realizePath7 ![false,true,true,false,true,false,false] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).2 (by rfl)
  have h1 := (hg 1).1 (by rfl)
  have h2 := (hg 2).1 (by rfl)
  have h3 := (hg 3).2 (by rfl)
  have h4 := (hg 4).1 (by rfl)
  have h5 := (hg 5).2 (by rfl)
  have h6 := (hg 6).2 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_block1 : ¬ Separable realizePath7 ![true,true,false,false,false,true,false] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).1 (by rfl)
  have h1 := (hg 1).1 (by rfl)
  have h2 := (hg 2).2 (by rfl)
  have h3 := (hg 3).2 (by rfl)
  have h4 := (hg 4).2 (by rfl)
  have h5 := (hg 5).1 (by rfl)
  have h6 := (hg 6).2 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_block2 : ¬ Separable realizePath7 ![true,false,true,false,true,true,false] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).1 (by rfl)
  have h1 := (hg 1).2 (by rfl)
  have h2 := (hg 2).1 (by rfl)
  have h3 := (hg 3).2 (by rfl)
  have h4 := (hg 4).1 (by rfl)
  have h5 := (hg 5).1 (by rfl)
  have h6 := (hg 6).2 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_block3 : ¬ Separable realizePath7 ![false,true,false,true,false,false,true] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).2 (by rfl)
  have h1 := (hg 1).1 (by rfl)
  have h2 := (hg 2).2 (by rfl)
  have h3 := (hg 3).1 (by rfl)
  have h4 := (hg 4).2 (by rfl)
  have h5 := (hg 5).2 (by rfl)
  have h6 := (hg 6).1 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_block4 : ¬ Separable realizePath7 ![false,false,true,true,true,false,true] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).2 (by rfl)
  have h1 := (hg 1).2 (by rfl)
  have h2 := (hg 2).1 (by rfl)
  have h3 := (hg 3).1 (by rfl)
  have h4 := (hg 4).1 (by rfl)
  have h5 := (hg 5).2 (by rfl)
  have h6 := (hg 6).1 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_block5 : ¬ Separable realizePath7 ![true,false,false,true,false,true,true] := by
  intro hs
  obtain ⟨g, hg⟩ := (separable_iff_strictlySeparates realizePath7 _).mp hs
  have h0 := (hg 0).1 (by rfl)
  have h1 := (hg 1).2 (by rfl)
  have h2 := (hg 2).2 (by rfl)
  have h3 := (hg 3).1 (by rfl)
  have h4 := (hg 4).2 (by rfl)
  have h5 := (hg 5).1 (by rfl)
  have h6 := (hg 6).1 (by rfl)
  have v4 := realizePath7_affine4 g
  have v5 := realizePath7_affine5 g
  have v6 := realizePath7_affine6 g
  linarith

lemma realizePath7_blocks (c : Fin 7 → Bool) (hc : Balanced realizePath7Tiles c) : ¬ Separable realizePath7 c := by
  have hcases := (by unfold Balanced realizePath7Tiles; decide +kernel : ∀ c : Fin 7 → Bool, Balanced realizePath7Tiles c → (∀ i, c i = ![false,true,true,false,true,false,false] i) ∨ (∀ i, c i = ![true,true,false,false,false,true,false] i) ∨ (∀ i, c i = ![true,false,true,false,true,true,false] i) ∨ (∀ i, c i = ![false,true,false,true,false,false,true] i) ∨ (∀ i, c i = ![false,false,true,true,true,false,true] i) ∨ (∀ i, c i = ![true,false,false,true,false,true,true] i)) c hc
  rcases hcases with h | h | h | h | h | h
  · rw [funext h]; exact realizePath7_block0
  · rw [funext h]; exact realizePath7_block1
  · rw [funext h]; exact realizePath7_block2
  · rw [funext h]; exact realizePath7_block3
  · rw [funext h]; exact realizePath7_block4
  · rw [funext h]; exact realizePath7_block5

end Laminar
