/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorChildren
import Laminar.SeparatorFixtureProofs
import verification.Layer2aControlFacts
noncomputable section
namespace Laminar.Layer2bControls
open Laminar Laminar.BisectionFixtures Laminar.SeparatorFixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def coord (j : Fin 2) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj j).toAffineMap
def squareOther : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := coord 0 + coord 1 - AffineMap.const ℝ (Fin 2 → ℝ) 1
def square : Config 4 2 := ![![0,0], ![1,0], ![1,1], ![0,1]]
def squareQ : Fin 4 → Fin 2 → ℚ := ![![0,0], ![1,0], ![1,1], ![0,1]]
lemma square_gp : GeneralPosition square := by
  have hm : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      Layer2aControls.rationalOrient2 squareQ ![a,b,c] ≠ 0 := by decide +kernel
  convert Layer2aControls.gp_of_rational2 (by decide) squareQ hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [square,squareQ]

lemma pair_section {n k : ℕ} (X : Config n k) (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (g t : (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (hga : g (X a) = 0) (hgb : g (X b) = 0)
    (hbound : ∀ y ∈ convexHull ℝ (X '' (S : Set (Fin n))), g y = 0 → 0 ≤ t y ∧ t y ≤ 1)
    (hrep : ∀ y, g y = 0 → (1-t y) • X a + t y • X b = y) :
    convexHull ℝ (X '' (S : Set (Fin n))) ∩ {y | g y = 0} =
      convexHull ℝ (X '' (↑({a,b} : Finset (Fin n)) : Set (Fin n))) := by
  classical
  apply Set.Subset.antisymm
  · rintro y ⟨hy,hgy⟩
    obtain ⟨h0,h1⟩ := hbound y hy hgy
    rw [← hrep y hgy]
    exact (convex_convexHull ℝ (X '' (↑({a,b} : Finset (Fin n)) : Set (Fin n))))
      (subset_convexHull ℝ _ ⟨a,by simp,rfl⟩) (subset_convexHull ℝ _ ⟨b,by simp,rfl⟩)
      (by linarith) h0 (by ring)
  · intro y hy
    refine ⟨labels_hull_mono X (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hy, hull_form_zero X {a,b} g ?_ y hy⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption

lemma square_bounds {y : Fin 2 → ℝ}
    (hy : y ∈ convexHull ℝ (square '' (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)))) :
    0 ≤ y 0 ∧ y 0 ≤ 1 := by
  have h0 := hull_nonneg_form square Finset.univ (coord 0)
    (by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square]) y hy
  have h1 := hull_nonneg_form square Finset.univ (AffineMap.const ℝ (Fin 2 → ℝ) 1 - coord 0)
    (by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square]) y hy
  change 0 ≤ y 0 at h0
  change 0 ≤ 1-y 0 at h1
  exact ⟨h0,by linarith⟩

lemma square_section02 :
    convexHull ℝ (square '' (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))) ∩ {y | (coord 0 - coord 1) y = 0} =
      convexHull ℝ (square '' (↑({0,2} : Finset (Fin 4)) : Set (Fin 4))) := by
  apply pair_section square Finset.univ 0 2 (by simp) (by simp) (coord 0 - coord 1) (coord 0)
    (by norm_num [squareOther,coord,square]) (by norm_num [squareOther,coord,square])
  · intro y hy _; exact square_bounds hy
  · intro y hy; change y 0-y 1 = 0 at hy
    ext j; fin_cases j <;> simp [squareOther,coord,square] <;> linarith

lemma square_section13 :
    convexHull ℝ (square '' (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))) ∩ {y | (squareOther) y = 0} =
      convexHull ℝ (square '' (↑({1,3} : Finset (Fin 4)) : Set (Fin 4))) := by
  apply pair_section square Finset.univ 1 3 (by simp) (by simp)
    (squareOther) (AffineMap.const ℝ (Fin 2 → ℝ) 1 - coord 0)
    (by norm_num [squareOther,coord,square]) (by norm_num [squareOther,coord,square])
  · intro y hy _; obtain ⟨h0,h1⟩ := square_bounds hy
    change 0 ≤ 1-y 0 ∧ 1-y 0 ≤ 1
    constructor <;> linarith
  · intro y hy; change y 0+y 1-1 = 0 at hy
    ext j; fin_cases j <;> simp [squareOther,coord,square] <;> linarith

lemma square_separators : SeparatingIn square Finset.univ {0,2} ∧ SeparatingIn square Finset.univ {1,3} := by
  constructor
  · apply (separatingIn_iff_section square (by decide) square_gp (g := coord 0 - coord 1) ?_).mpr square_section02
    exact ⟨Finset.subset_univ _,by decide,
      by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square,Fin.ext_iff] at *,
      ⟨1,by simp,by norm_num [squareOther,coord,square]⟩,⟨3,by simp,by norm_num [squareOther,coord,square]⟩,
      by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  · apply (separatingIn_iff_section square (by decide) square_gp
      (g := squareOther) ?_).mpr square_section13
    exact ⟨Finset.subset_univ _,by decide,
      by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square,Fin.ext_iff] at *,
      ⟨2,by simp,by norm_num [squareOther,coord,square]⟩,⟨0,by simp,by norm_num [squareOther,coord,square]⟩,
      by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩

lemma square_midpoint02 : (![1/2,1/2] : Fin 2 → ℝ) ∈
    intrinsicInterior ℝ (convexHull ℝ (square '' (↑({0,2} : Finset (Fin 4)) : Set (Fin 4)))) := by
  obtain ⟨y,hy,hz⟩ := affine_zero_in_intrinsicInterior (coord 0 - AffineMap.const ℝ (Fin 2 → ℝ) (1/2))
    (convex_convexHull ℝ (square '' (↑({0,2} : Finset (Fin 4)) : Set (Fin 4))))
    (subset_convexHull ℝ _ ⟨0,by simp,rfl⟩) (subset_convexHull ℝ _ ⟨2,by simp,rfl⟩)
    (by norm_num [squareOther,coord,square]) (by norm_num [squareOther,coord,square])
  have he := hull_form_zero square {0,2} (coord 0 - coord 1)
    (by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square,Fin.ext_iff] at *) y (intrinsicInterior_subset hy)
  have hye : y = ![1/2,1/2] := by
    change y 0 - 1/2 = 0 at hz
    change y 0-y 1 = 0 at he
    ext j; fin_cases j <;> simp <;> linarith
  simpa [hye] using hy

lemma square_midpoint13 : (![1/2,1/2] : Fin 2 → ℝ) ∈
    intrinsicInterior ℝ (convexHull ℝ (square '' (↑({1,3} : Finset (Fin 4)) : Set (Fin 4)))) := by
  obtain ⟨y,hy,hz⟩ := affine_zero_in_intrinsicInterior (coord 0 - AffineMap.const ℝ (Fin 2 → ℝ) (1/2))
    (convex_convexHull ℝ (square '' (↑({1,3} : Finset (Fin 4)) : Set (Fin 4))))
    (subset_convexHull ℝ _ ⟨3,by simp,rfl⟩) (subset_convexHull ℝ _ ⟨1,by simp,rfl⟩)
    (by norm_num [squareOther,coord,square]) (by norm_num [squareOther,coord,square])
  have he := hull_form_zero square {1,3} (squareOther)
    (by intro i hi; fin_cases i <;> norm_num [squareOther,coord,square,Fin.ext_iff] at *) y (intrinsicInterior_subset hy)
  have hye : y = ![1/2,1/2] := by
    change y 0 - 1/2 = 0 at hz
    change y 0+y 1-1 = 0 at he
    ext j; fin_cases j <;> simp <;> linarith
  simpa [hye] using hy

/-- Control 1 reaches the crossing in dimension two. -/
theorem dimension_three_needed : GeneralPosition square ∧
    SeparatingIn square Finset.univ {0,2} ∧ SeparatingIn square Finset.univ {1,3} ∧
    ({0,2} : Finset (Fin 4)) ≠ {1,3} ∧
    (![1/2,1/2] : Fin 2 → ℝ) ∈ intrinsicInterior ℝ (convexHull ℝ (square '' (↑({0,2} : Finset (Fin 4)) : Set (Fin 4)))) ∧
    (![1/2,1/2] : Fin 2 → ℝ) ∈ intrinsicInterior ℝ (convexHull ℝ (square '' (↑({1,3} : Finset (Fin 4)) : Set (Fin 4)))) :=
  ⟨square_gp,square_separators.1,square_separators.2,by decide,square_midpoint02,square_midpoint13⟩


def line3 : Config 3 1 := ![![0],![1],![2]]
def lineForm : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj 0).toAffineMap - AffineMap.const ℝ _ 1

lemma line3_gp : GeneralPosition line3 := by
  apply (generalPosition_iff_orient_ne_zero (by decide) line3).mpr
  intro s hs
  have h := hs.ne (show (0 : Fin 2) ≠ 1 by decide)
  have he : s = ![s 0,s 1] := by ext i; fin_cases i <;> rfl
  rw [he]
  generalize s 0 = a at *
  generalize s 1 = b at *
  change (Matrix.of (fun i : Fin 2 => homog (fun j : Fin 2 => line3 (![a,b] j)) i)).det ≠ 0
  rw [Matrix.det_fin_two]
  fin_cases a <;> fin_cases b <;> norm_num [homog,line3,Fin.ext_iff] at *

lemma line3_split : SplitWitness line3 Finset.univ ∅ {1} lineForm := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨2,by simp,by norm_num [line3,lineForm]⟩,
    ⟨0,by simp,by norm_num [line3,lineForm]⟩,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  intro i hi
  have he : i = 1 := Finset.mem_singleton.mp hi
  subst i
  norm_num [line3,lineForm]

lemma line3_section :
    convexHull ℝ (line3 '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))) ∩ {y | lineForm y = 0} =
      convexHull ℝ (line3 '' (↑({1} : Finset (Fin 3)) : Set (Fin 3))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨_,hy⟩
    have he : y = line3 1 := by
      change y 0 - 1 = 0 at hy
      ext j; fin_cases j; norm_num [line3]; linarith
    rw [he]
    exact subset_convexHull ℝ _ ⟨1,by simp,rfl⟩
  · intro y hy
    exact ⟨labels_hull_mono line3 (Finset.subset_univ _) hy,
      hull_form_zero line3 {1} lineForm line3_split.2.2.1 y hy⟩

lemma line3_not_separator : ¬ SeparatingIn line3 Finset.univ {1} := by
  intro h
  apply h.2.2.1 1 (by simp)
  have hh := Layer2aControls.midpoint_mem line3 (Finset.univ.erase 1) (a := 0) (b := 2) (by decide) (by decide)
  convert hh using 1
  ext j; fin_cases j; norm_num [line3]

/-- Control 3 reaches the nonvertex obstruction in dimension one. -/
theorem dimension_two_needed : GeneralPosition line3 ∧ SplitWitness line3 Finset.univ ∅ {1} lineForm ∧
    convexHull ℝ (line3 '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))) ∩ {y | lineForm y = 0} =
      convexHull ℝ (line3 '' (↑({1} : Finset (Fin 3)) : Set (Fin 3))) ∧
    ¬ SeparatingIn line3 Finset.univ {1} := ⟨line3_gp,line3_split,line3_section,line3_not_separator⟩

lemma bipyramid_split012 : SplitWitness bipyramid Finset.univ ∅ {0,1,2} (axis 2) := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨3,by simp,by norm_num [axis,bipyramid]⟩,
    ⟨4,by simp,by norm_num [axis,bipyramid]⟩,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *

lemma bipyramid_facet_crossing : ∃ y ∈ intrinsicInterior ℝ
    (convexHull ℝ (bipyramid '' (↑({0,3,4} : Finset (Fin 5)) : Set (Fin 5)))), axis 2 y = 0 := by
  exact affine_zero_in_intrinsicInterior (axis 2)
    (convex_convexHull ℝ (bipyramid '' (↑({0,3,4} : Finset (Fin 5)) : Set (Fin 5))))
    (subset_convexHull ℝ _ ⟨4,by simp,rfl⟩) (subset_convexHull ℝ _ ⟨3,by simp,rfl⟩)
    (by norm_num [axis,bipyramid]) (by norm_num [axis,bipyramid])

lemma bipyramid_synthetic_not_admissible : ¬ AdmissibleSplit bipyramid Finset.univ {{0,3,4}} {0,1,2} := by
  rintro ⟨f,hw⟩
  obtain ⟨y,hy,hz⟩ := bipyramid_facet_crossing
  obtain ⟨r,hr⟩ := form_multiple_on bipyramid bipyramid_gp (by decide : ({0,1,2} : Finset (Fin 5)).card = 3)
    f (axis 2) hw.2.2.1 bipyramid_split012.2.2.1 (p := 3) (by norm_num [axis,bipyramid])
  apply hw.2.2.2.2.2 {0,3,4} (by simp) y hy
  rw [hr]
  change r * axis 2 y = 0
  rw [hz,mul_zero]

/-- Control 4 reaches the inherited-facet obstruction, and proves that the state is unreached. -/
theorem reached_needed : SeparatingIn bipyramid Finset.univ {0,1,2} ∧
    ¬ SupportingIn bipyramid Finset.univ {0,3,4} ∧
    ¬ AdmissibleSplit bipyramid Finset.univ {{0,3,4}} {0,1,2} ∧
    ¬ Reached bipyramid Finset.univ {{0,3,4}} ∧
    ∃ y ∈ intrinsicInterior ℝ (convexHull ℝ (bipyramid '' (↑({0,3,4} : Finset (Fin 5)) : Set (Fin 5)))), axis 2 y = 0 := by
  refine ⟨bipyramid_separating,?_,bipyramid_synthetic_not_admissible,?_,bipyramid_facet_crossing⟩
  · intro hF
    obtain ⟨y,hy,hz⟩ := bipyramid_facet_crossing
    exact separating_avoids_supporting bipyramid bipyramid_gp bipyramid_split012 bipyramid_separating hF y hy hz
  · intro hr
    exact bipyramid_synthetic_not_admissible (reached_separating_admissible bipyramid bipyramid_gp hr bipyramid_separating)


def badCut : Config 6 2 := ![![3,-2],![5,-1],![6,5],![5,4],![2,-6],![1,6]]
def badCutQ : Fin 6 → Fin 2 → ℚ := ![![3,-2],![5,-1],![6,5],![5,4],![2,-6],![1,6]]
def cutForm : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 7 - coord 0 + (2 : ℝ) • coord 1
def childForm : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := (7 : ℝ) • coord 0 - (3 : ℝ) • coord 1 - AffineMap.const ℝ _ 27

lemma badCut_gp : GeneralPosition badCut := by
  have hm : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      Layer2aControls.rationalOrient2 badCutQ ![a,b,c] ≠ 0 := by decide +kernel
  convert Layer2aControls.gp_of_rational2 (by decide) badCutQ hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [badCut,badCutQ]

lemma badCut_witness : SplitWitness badCut Finset.univ ∅ {0,1} cutForm := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨2,by simp,by norm_num [cutForm,coord,badCut]⟩,
    ⟨4,by simp,by norm_num [cutForm,coord,badCut]⟩,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  intro i hi; fin_cases i <;> norm_num [cutForm,coord,badCut,Fin.ext_iff] at *

lemma badCut_child : childPts badCut Finset.univ {0,1} cutForm = {0,1,2,3,5} := by
  ext i; fin_cases i <;> norm_num [childPts,cutForm,coord,badCut,Fin.ext_iff]

lemma badCut_zero_not_vertex : badCut 0 ∈ convexHull ℝ
    (badCut '' (↑(Finset.univ.erase 0 : Finset (Fin 6)) : Set (Fin 6))) := by
  have h := triple_mem_hull badCut (Finset.univ.erase 0) 1 4 5 (by decide) (by decide) (by decide)
    (16/41) (18/41) (7/41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  ext j; fin_cases j <;> norm_num [badCut]

lemma badCut_section_failure :
    convexHull ℝ (badCut '' (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))) ∩ {y | cutForm y = 0} ≠
      convexHull ℝ (badCut '' (↑({0,1} : Finset (Fin 6)) : Set (Fin 6))) := by
  let c : Fin 2 → ℝ := ![43/25,-66/25]
  have hc : c ∈ convexHull ℝ (badCut '' (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))) := by
    have h := triple_mem_hull badCut Finset.univ 4 5 4 (by simp) (by simp) (by simp)
      (18/25) (7/25) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    ext j; fin_cases j <;> norm_num [c,badCut]
  have hcz : cutForm c = 0 := by norm_num [cutForm,coord,c]
  intro he
  have hct : c ∈ convexHull ℝ (badCut '' (↑({0,1} : Finset (Fin 6)) : Set (Fin 6))) := he ▸ ⟨hc,hcz⟩
  have h := hull_nonneg_form badCut {0,1} (coord 0 - AffineMap.const ℝ (Fin 2 → ℝ) 3)
    (by intro i hi; fin_cases i <;> norm_num [coord,badCut,Fin.ext_iff] at *) c hct
  norm_num [coord,c] at h

lemma badCut_child_section :
    convexHull ℝ (badCut '' (↑({0,1,2,3,5} : Finset (Fin 6)) : Set (Fin 6))) ∩ {y | childForm y = 0} =
      convexHull ℝ (badCut '' (↑({0,2} : Finset (Fin 6)) : Set (Fin 6))) := by
  apply pair_section badCut {0,1,2,3,5} 0 2 (by decide) (by decide) childForm
    ((1/3 : ℝ) • (coord 0 - AffineMap.const ℝ (Fin 2 → ℝ) 3))
    (by norm_num [childForm,coord,badCut]) (by norm_num [childForm,coord,badCut])
  · intro y hy hgy
    have hlo := hull_nonneg_form badCut {0,1,2,3,5}
      (coord 0 - AffineMap.const ℝ (Fin 2 → ℝ) 3 - (1/10 : ℝ) • childForm)
      (by intro i hi; fin_cases i <;> norm_num [childForm,coord,badCut,Fin.ext_iff] at *) y hy
    have hhi := hull_nonneg_form badCut {0,1,2,3,5} (AffineMap.const ℝ (Fin 2 → ℝ) 6 - coord 0)
      (by intro i hi; fin_cases i <;> norm_num [coord,badCut,Fin.ext_iff] at *) y hy
    change 0 ≤ y 0 - 3 - 1/10 * childForm y at hlo
    change 0 ≤ 6-y 0 at hhi
    change 0 ≤ 1/3 * (y 0-3) ∧ 1/3 * (y 0-3) ≤ 1
    rw [hgy] at hlo
    constructor <;> linarith
  · intro y hgy
    change 7*y 0-3*y 1-27 = 0 at hgy
    ext j; fin_cases j <;> simp [coord,badCut] <;> linarith

lemma badCut_child_separator : SeparatingIn badCut {0,1,2,3,5} {0,2} := by
  apply (separatingIn_iff_section badCut (by decide) badCut_gp (g := childForm) ?_).mpr badCut_child_section
  refine ⟨by decide,by decide,?_,⟨1,by decide,by norm_num [childForm,coord,badCut]⟩,
    ⟨3,by decide,by norm_num [childForm,coord,badCut]⟩,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  intro i hi; fin_cases i <;> norm_num [childForm,coord,badCut,Fin.ext_iff] at *

/-- Control 2 reaches the new separator created by a non-separating cut. -/
theorem separating_cut_needed : GeneralPosition badCut ∧ SplitWitness badCut Finset.univ ∅ {0,1} cutForm ∧
    ¬ SeparatingIn badCut Finset.univ {0,1} ∧
    convexHull ℝ (badCut '' (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))) ∩ {y | cutForm y = 0} ≠
      convexHull ℝ (badCut '' (↑({0,1} : Finset (Fin 6)) : Set (Fin 6))) ∧
    childPts badCut Finset.univ {0,1} cutForm = {0,1,2,3,5} ∧
    SeparatingIn badCut (childPts badCut Finset.univ {0,1} cutForm) {0,2} ∧
    ¬ SeparatingIn badCut Finset.univ {0,2} ∧ ({0,2} : Finset (Fin 6)) ≠ {0,1} := by
  refine ⟨badCut_gp,badCut_witness,?_,badCut_section_failure,badCut_child,?_,?_,by decide⟩
  · intro h; exact h.2.2.1 0 (by simp) badCut_zero_not_vertex
  · rw [badCut_child]; exact badCut_child_separator
  · intro h; exact h.2.2.1 0 (by simp) badCut_zero_not_vertex
end Laminar.Layer2bControls
