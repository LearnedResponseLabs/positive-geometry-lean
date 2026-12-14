/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SectionSix
import Laminar.PositiveFill

noncomputable section
open scoped Matrix
namespace Laminar.Layer6Controls
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def NoSegmentTriangle {n : ℕ} (X : Config n 3) (col : Fin n → Bool) : Prop :=
  ¬ ∃ a b c d e : Fin n, a ≠ b ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ col a = col b ∧ col c = col d ∧ col d = col e ∧
    col a ≠ col c ∧ (segment ℝ (X a) (X b) ∩ convexHull ℝ {X c,X d,X e}).Nonempty

def NoColourPattern {n : ℕ} (col : Fin n → Bool) : Prop :=
  ∀ a b c d e : Fin n, a ≠ b → c ≠ d → c ≠ e → d ≠ e → col a = col b → col c = col d → col d = col e →
    col a ≠ col c → False

lemma no_pattern_no_triangle {n : ℕ} (X : Config n 3) (col : Fin n → Bool) (hn : NoColourPattern col) :
    NoSegmentTriangle X col := by
  rintro ⟨a,b,c,d,e,hab,hcd,hce,hde,hcolab,hcolcd,hcolde,hcolac,_⟩
  exact hn a b c d e hab hcd hce hde hcolab hcolcd hcolde hcolac

def interiorColour : Fin 5 → Bool := ![true,true,true,true,false]

lemma interior_not_separable : ¬ Separable CellFixtures.tetraPlus interiorColour := by
  rintro ⟨a,b,h⟩
  have h0 := (h 0).1 rfl
  have h1 := (h 1).1 rfl
  have h2 := (h 2).1 rfl
  have h3 := (h 3).1 rfl
  have h4 := (h 4).2 rfl
  norm_num [CellFixtures.tetraPlus,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  linarith

theorem C1_convex_position_needed : GeneralPosition CellFixtures.tetraPlus ∧
    ¬ Separable CellFixtures.tetraPlus interiorColour ∧ NoSegmentTriangle CellFixtures.tetraPlus interiorColour :=
  ⟨CellFixtures.tetraPlus_gp,interior_not_separable,
    no_pattern_no_triangle _ _ (by unfold NoColourPattern; decide +kernel)⟩

def square : Config 4 3 := ![![0,0,0],![1,0,0],![1,1,0],![0,1,0]]
def squareColour : Fin 4 → Bool := ![true,false,true,false]

def form (a : Fin 3 → ℝ) (b : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun x => a ⬝ᵥ x
     map_add' := fun x y => dotProduct_add a x y
     map_smul' := by intro r x; simp [dotProduct_smul] } : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap +
    AffineMap.const ℝ _ b

lemma form_apply (a : Fin 3 → ℝ) (b : ℝ) (x : Fin 3 → ℝ) : form a b x = a ⬝ᵥ x + b := rfl

lemma convexPosition_of_forms {n : ℕ} (X : Config n 3)
    (hf : ∀ i, ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, g (X i) = 0 ∧ ∀ j, j ≠ i → 0 < g (X j)) :
    ConvexPosition X := by
  intro i hi
  obtain ⟨g,hg,hpos⟩ := hf i
  have hp : 0 < g (X i) := by
    apply convexHull_min (t := g ⁻¹' Set.Ioi 0) ?_ ((convex_Ioi (0 : ℝ)).affine_preimage g) hi
    rintro _ ⟨j,hj,rfl⟩
    exact hpos j hj
  linarith

lemma square_convex : ConvexPosition square := by
  apply convexPosition_of_forms
  intro i
  refine ⟨form (![![1,1,0],![-1,1,0],![-1,-1,0],![1,-1,0]] i) (![0,1,2,1] i),?_,?_⟩
  · fin_cases i <;> norm_num [form_apply,square,dotProduct,Fin.sum_univ_succ]
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num [form_apply,square,dotProduct,Fin.sum_univ_succ] at *

lemma square_not_separable : ¬ Separable square squareColour := by
  rintro ⟨a,b,h⟩
  have h0 := (h 0).1 rfl
  have h1 := (h 1).2 rfl
  have h2 := (h 2).1 rfl
  have h3 := (h 3).2 rfl
  norm_num [square,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3
  linarith

theorem C2_general_position_needed : ConvexPosition square ∧ ¬ Separable square squareColour ∧
    NoSegmentTriangle square squareColour :=
  ⟨square_convex,square_not_separable,no_pattern_no_triangle _ _ (by unfold NoColourPattern; decide +kernel)⟩

def moment5 : Config 5 3 := fun i => ![(i : ℝ)+1,((i : ℝ)+1)^2,((i : ℝ)+1)^3]
def moment5Tiles : Finset (Finset (Fin 5)) := {{0,1,2,4},{0,2,3,4}}

lemma moment5_positive : AllPositive moment5 := by
  intro s hs
  have hm : homog (moment5 ∘ s) = Matrix.vandermonde (fun i => (s i : ℝ)+1) := by
    ext i j
    fin_cases j <;> simp [homog,moment5,Matrix.vandermonde,Function.comp_def]
  unfold orient
  rw [hm,Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  apply sub_pos.mpr
  simp only [add_lt_add_iff_right]
  exact_mod_cast hs (Finset.mem_Ioi.mp hj)

lemma moment5_gp : GeneralPosition moment5 := allPositive_gp _ (by decide) moment5_positive
lemma moment5_stacking : Stacking moment5 Finset.univ moment5Tiles := by
  have he : positiveTiles 1 = moment5Tiles := by decide +kernel
  rw [← he]
  exact positive_stacking _ moment5_positive

lemma moment5_balanced_cases (c : Fin 5 → Bool) (hc : Balanced moment5Tiles c) :
    c = ![false,false,true,false,true] ∨ c = ![false,true,false,true,true] ∨
    c = ![false,true,true,true,false] ∨ c = ![true,false,false,false,true] ∨
    c = ![true,false,true,false,false] ∨ c = ![true,true,false,true,false] := by
  have hall : ∀ c : Fin 5 → Bool, Balanced moment5Tiles c →
      c = ![false,false,true,false,true] ∨ c = ![false,true,false,true,true] ∨
      c = ![false,true,true,true,false] ∨ c = ![true,false,false,false,true] ∨
      c = ![true,false,true,false,false] ∨ c = ![true,true,false,true,false] := by unfold Balanced; decide +kernel
  exact hall c hc

lemma moment5_all_separable (c : Fin 5 → Bool) (hc : Balanced moment5Tiles c) : Separable moment5 c := by
  rcases moment5_balanced_cases c hc with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨![140/3,-14,4/3],-49,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]
  · refine ⟨![68/3,-10,4/3],-15,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]
  · refine ⟨![4,-2/3,0],-13/3,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]
  · refine ⟨![-4,2/3,0],13/3,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]
  · refine ⟨![-68/3,10,-4/3],15,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]
  · refine ⟨![-140/3,14,-4/3],49,?_⟩
    intro i; fin_cases i <;> norm_num [moment5,dotProduct,Fin.sum_univ_succ]

theorem C3_six_labels_needed : GeneralPosition moment5 ∧ Stacking moment5 Finset.univ moment5Tiles ∧
    ∀ c, Balanced moment5Tiles c → Separable moment5 c :=
  ⟨moment5_gp,moment5_stacking,moment5_all_separable⟩

def oneColour : Fin 5 → Bool := fun i => decide (i = 1)
def oneForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := form ![4,-1,0] (-15/4)

lemma one_separates : StrictlySeparates moment5 oneForm oneColour := by
  intro i
  fin_cases i <;> norm_num [oneColour,oneForm,form_apply,moment5,dotProduct,Fin.sum_univ_succ]

lemma one_three_corners : (sectionCorners moment5 moment5Tiles oneColour oneForm).ncard = 3 := by
  have he : sectionMixedPairs moment5Tiles oneColour =
      (↑({(1,0),(1,2),(1,4)} : Finset (Fin 5 × Fin 5)) : Set (Fin 5 × Fin 5)) := by
    ext p
    rcases p with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [sectionMixedPairs,moment5Tiles,oneColour]
  rw [sectionCorners_image,(section_cross_injOn moment5 moment5_gp moment5_stacking one_separates).ncard_image,
    he,Set.ncard_coe_finset]
  decide +kernel

theorem C4_balance_needed_for_count : GeneralPosition moment5 ∧ Stacking moment5 Finset.univ moment5Tiles ∧
    StrictlySeparates moment5 oneForm oneColour ∧ ¬ Balanced moment5Tiles oneColour ∧
    (sectionCorners moment5 moment5Tiles oneColour oneForm).ncard = 3 ∧
    (sectionCorners moment5 moment5Tiles oneColour oneForm).ncard ≠ 2 * 5 - 4 := by
  refine ⟨moment5_gp,moment5_stacking,one_separates,by unfold Balanced; decide +kernel,one_three_corners,?_⟩
  rw [one_three_corners]
  decide

lemma one_tile_corners : tileCorners moment5 {0,1,2,4} oneColour oneForm =
    sectionCorners moment5 moment5Tiles oneColour oneForm := by
  ext q
  constructor
  · rintro ⟨a,ha,b,hb,hca,hcb,hq⟩
    exact ⟨a,b,hca,hcb,⟨{0,1,2,4},by decide,ha,hb⟩,hq⟩
  · rintro ⟨a,b,hca,hcb,he,hq⟩
    have hlocal : ∀ a b : Fin 5, oneColour a = true → oneColour b = false →
        (∃ T ∈ moment5Tiles, a ∈ T ∧ b ∈ T) → a ∈ ({0,1,2,4} : Finset (Fin 5)) ∧ b ∈ ({0,1,2,4} : Finset (Fin 5)) := by
      decide +kernel
    exact ⟨a,(hlocal a b hca hcb he).1,b,(hlocal a b hca hcb he).2,hca,hcb,hq⟩

theorem C6_balance_needed_for_tile : GeneralPosition moment5 ∧ Stacking moment5 Finset.univ moment5Tiles ∧
    StrictlySeparates moment5 oneForm oneColour ∧ ({0,1,2,4} : Finset (Fin 5)) ∈ moment5Tiles ∧
    (tileCorners moment5 {0,1,2,4} oneColour oneForm).ncard = 3 ∧
    (tileCorners moment5 {0,1,2,4} oneColour oneForm).ncard ≠ 4 := by
  rw [one_tile_corners,one_three_corners]
  exact ⟨moment5_gp,moment5_stacking,one_separates,by decide, rfl,by decide⟩

end Laminar.Layer6Controls
