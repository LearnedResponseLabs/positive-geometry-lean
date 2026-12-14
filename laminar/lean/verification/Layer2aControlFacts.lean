/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.BisectionReachedFixture
noncomputable section
namespace Laminar.Layer2aControls
open Laminar Laminar.BisectionFixtures Laminar.CellFixtures
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def nongp : Config 6 2 := ![![0,0], ![2,0], ![0,2], ![1,0], ![3,-1], ![1,-2]]
def square : Config 4 2 := ![![0,0], ![1,1], ![1,0], ![0,1]]
def squareQ : Fin 4 → Fin 2 → ℚ := ![![0,0], ![1,1], ![1,0], ![0,1]]

lemma orient_two {n : ℕ} (X : Config n 2) (s : Fin 3 → Fin n) :
    orient X s = (X (s 1) 0 * X (s 2) 1 - X (s 1) 1 * X (s 2) 0) -
      (X (s 0) 0 * X (s 2) 1 - X (s 0) 1 * X (s 2) 0) +
      (X (s 0) 0 * X (s 1) 1 - X (s 0) 1 * X (s 1) 0) := by
  simp [orient, homog, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  ring

def rationalOrient2 {n : ℕ} (X : Fin n → Fin 2 → ℚ) (s : Fin 3 → Fin n) : ℚ :=
  (X (s 1) 0 * X (s 2) 1 - X (s 1) 1 * X (s 2) 0) -
      (X (s 0) 0 * X (s 2) 1 - X (s 0) 1 * X (s 2) 0) +
      (X (s 0) 0 * X (s 1) 1 - X (s 0) 1 * X (s 1) 0)

lemma orient2_cast {n : ℕ} (X : Fin n → Fin 2 → ℚ) (s : Fin 3 → Fin n) :
    orient (fun i j => (X i j : ℝ)) s = (rationalOrient2 X s : ℝ) := by
  simp only [orient_two, rationalOrient2]
  push_cast
  rfl

lemma gp_of_rational2 {n : ℕ} (hn : 3 ≤ n) (X : Fin n → Fin 2 → ℚ)
    (h : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → rationalOrient2 X ![a,b,c] ≠ 0) :
    GeneralPosition (fun i j => (X i j : ℝ)) := by
  apply (generalPosition_iff_orient_ne_zero hn _).mpr
  intro s hs
  rw [orient2_cast]
  apply Rat.cast_ne_zero.mpr
  have he : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))

lemma square_gp : GeneralPosition square := by
  have hm : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → rationalOrient2 squareQ ![a,b,c] ≠ 0 := by decide +kernel
  convert gp_of_rational2 (by decide) squareQ hm using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [square, squareQ]

lemma midpoint_mem {n k : ℕ} (X : Config n k) (S : Finset (Fin n)) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) :
    (1/2 : ℝ) • X a + (1/2 : ℝ) • X b ∈ convexHull ℝ (X '' (S : Set (Fin n))) := by
  have haH : X a ∈ convexHull ℝ (X '' (S : Set (Fin n))) := subset_convexHull ℝ _ ⟨a,ha,rfl⟩
  have hbH : X b ∈ convexHull ℝ (X '' (S : Set (Fin n))) := subset_convexHull ℝ _ ⟨b,hb,rfl⟩
  exact (convex_convexHull ℝ _) haH hbH (by norm_num) (by norm_num) (by norm_num)

/-- Control 1: the overlapping point survives despite disjoint label sets and interiors. -/
theorem contact_without_gp :
    ¬ GeneralPosition nongp ∧
    Disjoint (interior (convexHull ℝ (nongp '' ({0,1,2} : Set (Fin 6)))))
      (interior (convexHull ℝ (nongp '' ({3,4,5} : Set (Fin 6))))) ∧
    (![1,0] : Fin 2 → ℝ) ∈ convexHull ℝ (nongp '' ({0,1,2} : Set (Fin 6))) ∧
    (![1,0] : Fin 2 → ℝ) ∈ convexHull ℝ (nongp '' ({3,4,5} : Set (Fin 6))) ∧
    ({0,1,2} ∩ {3,4,5} : Finset (Fin 6)) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro hg
    have hn := (generalPosition_iff_orient_ne_zero (by decide) nongp).mp hg
      ![0,1,3] (by decide)
    norm_num [orient_two, nongp] at hn
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using hulls_disjoint_of_sides nongp {0,1,2} {3,4,5}
      (LinearMap.proj (1 : Fin 2)).toAffineMap
      (by intro i hi; fin_cases i <;> norm_num [nongp, Fin.ext_iff] at *)
      (by intro i hi; fin_cases i <;> norm_num [nongp, Fin.ext_iff] at *)
      (p := ![0,1]) (by norm_num)
  · have h := midpoint_mem nongp {0,1,2} (a := 0) (b := 1) (by decide) (by decide)
    have he : (1/2 : ℝ) • nongp 0 + (1/2 : ℝ) • nongp 1 = ![1,0] := by
      ext j; fin_cases j <;> norm_num [nongp]
    simpa only [he, Finset.coe_insert, Finset.coe_singleton] using h
  · exact subset_convexHull ℝ _ ⟨3, by simp, rfl⟩

lemma hull_interior_empty_of_zero {n k : ℕ} (X : Config n k) (S : Finset (Fin n))
    (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (hz : ∀ a ∈ S, g (X a) = 0)
    {p : Fin k → ℝ} (hp : 0 < g p) : interior (convexHull ℝ (X '' (S : Set (Fin n)))) = ∅ := by
  exact disjoint_self.mp (hulls_disjoint_of_sides X S S g
    (fun a ha => (hz a ha).ge) (fun a ha => (hz a ha).le) hp)

/-- Control 2: general position alone does not prevent crossing segments with empty interiors. -/
theorem contact_without_size :
    GeneralPosition square ∧
    interior (convexHull ℝ (square '' ({0,1} : Set (Fin 4)))) = ∅ ∧
    interior (convexHull ℝ (square '' ({2,3} : Set (Fin 4)))) = ∅ ∧
    (![1/2,1/2] : Fin 2 → ℝ) ∈ convexHull ℝ (square '' ({0,1} : Set (Fin 4))) ∧
    (![1/2,1/2] : Fin 2 → ℝ) ∈ convexHull ℝ (square '' ({2,3} : Set (Fin 4))) ∧
    ({0,1} ∩ {2,3} : Finset (Fin 4)) = ∅ := by
  refine ⟨square_gp, ?_, ?_, ?_, ?_, by decide⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using hull_interior_empty_of_zero square {0,1}
      ((LinearMap.proj (0 : Fin 2)).toAffineMap - (LinearMap.proj (1 : Fin 2)).toAffineMap)
      (by intro i hi; fin_cases i <;> norm_num [square, Fin.ext_iff] at *)
      (p := ![1,0]) (by norm_num)
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using hull_interior_empty_of_zero square {2,3}
      ((LinearMap.proj (0 : Fin 2)).toAffineMap + (LinearMap.proj (1 : Fin 2)).toAffineMap - AffineMap.const ℝ _ 1)
      (by intro i hi; fin_cases i <;> norm_num [square, Fin.ext_iff] at *)
      (p := ![1,1]) (by norm_num)
  · have h := midpoint_mem square {0,1} (a := 0) (b := 1) (by decide) (by decide)
    have he : (1/2 : ℝ) • square 0 + (1/2 : ℝ) • square 1 = ![1/2,1/2] := by
      ext j; fin_cases j <;> norm_num [square]
    simpa only [he, Finset.coe_insert, Finset.coe_singleton] using h
  · have h := midpoint_mem square {2,3} (a := 2) (b := 3) (by decide) (by decide)
    have he : (1/2 : ℝ) • square 2 + (1/2 : ℝ) • square 3 = ![1/2,1/2] := by
      ext j; fin_cases j <;> norm_num [square]
    simpa only [he, Finset.coe_insert, Finset.coe_singleton] using h

def syntheticInh : Finset (Finset (Fin 5)) := {{0,1,4},{2,3,4}}
def skewForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := xForm + (3 : ℝ) • yForm +
  (LinearMap.proj (2 : Fin 3)).toAffineMap - AffineMap.const ℝ _ 1
@[simp] lemma skewForm_apply (y : Fin 3 → ℝ) : skewForm y = y 0 + 3*y 1 + y 2 - 1 := rfl

lemma synthetic_not_supporting : ∀ F ∈ syntheticInh, ¬ SupportingIn tetraPlus Finset.univ F := by
  intro F hF hsup
  have hs := supportingIn_supporting tetraPlus tetraPlus_gp hsup
  simp only [syntheticInh, Finset.mem_insert, Finset.mem_singleton] at hF
  rcases hF with rfl | rfl
  · have hh := hs.2 2 3 (by decide) (by decide) (by decide)
    rw [supporting_iff tetraPlus tetraPlus_gp] at hh
    norm_num [tetraPlus_circuit] at hh
  · have hh := hs.2 0 1 (by decide) (by decide) (by decide)
    rw [supporting_iff tetraPlus tetraPlus_gp] at hh
    norm_num [tetraPlus_circuit] at hh

lemma synthetic_split : SplitWitness tetraPlus Finset.univ syntheticInh {1,3,4} skewForm := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨2, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
  · intro i hi
    fin_cases i <;> norm_num [Fin.ext_iff, tetraPlus] at *
  · norm_num [tetraPlus]
  · norm_num [tetraPlus]
  · intro F hF
    simp only [syntheticInh, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · have h := affine_nonzero_on_facet tetraPlus {0,1,4} (-skewForm)
        (by intro i hi; fin_cases i <;> norm_num [tetraPlus, Fin.ext_iff] at *)
        (a := 0) (by simp) (by norm_num [tetraPlus])
      intro y hy
      exact neg_ne_zero.mp (h y hy)
    · apply affine_nonzero_on_facet tetraPlus {2,3,4} skewForm (a := 2)
      · intro i hi; fin_cases i <;> norm_num [tetraPlus, Fin.ext_iff] at *
      · simp
      · norm_num [tetraPlus]

/-- Control 3: the synthetic inherited state satisfies the criterion but admits the specified split. -/
theorem bridge_without_reached :
    (∀ F ∈ syntheticInh, ¬ SupportingIn tetraPlus Finset.univ F) ∧
    (((posSide tetraPlus).card ≤ 1 ∨ 3 ≤ (touched (posSide tetraPlus) syntheticInh).card) ∧
     ((negSide tetraPlus).card ≤ 1 ∨ 3 ≤ (touched (negSide tetraPlus) syntheticInh).card)) ∧
    AdmissibleSplit tetraPlus Finset.univ syntheticInh {1,3,4} ∧
    ¬ Terminal tetraPlus Finset.univ syntheticInh ∧
    ¬ Reached tetraPlus Finset.univ syntheticInh := by
  refine ⟨synthetic_not_supporting, ?_, ⟨skewForm, synthetic_split⟩, ?_, ?_⟩
  · rw [tetraPlus_sides.1, tetraPlus_sides.2]; decide
  · intro ht; exact ht {1,3,4} ⟨skewForm, synthetic_split⟩
  · intro hr
    exact synthetic_not_supporting {0,1,4} (by decide)
      (reached_inherited_supporting tetraPlus hr {0,1,4} (by decide))

lemma octo_unconstrained134 : SplitWitness octo octoCell ∅ {1,3,4} skewForm := by
  refine ⟨by decide, by decide, ?_, ⟨2, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
  · norm_num [octo]
  · norm_num [octo]
  · intro F hF; simp at hF

def sixUnconstrained : Finset (Finset (Fin 8)) :=
  {{2,3,4},{1,3,4},{1,2,4},{0,3,4},{0,2,4},{0,1,4}}

lemma sixUnconstrained_witnesses : ∀ τ ∈ sixUnconstrained, AdmissibleSplit octo octoCell ∅ τ := by
  intro τ hτ
  simp only [sixUnconstrained, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(3 : ℝ) • xForm + yForm + (LinearMap.proj (2 : Fin 3)).toAffineMap - AffineMap.const ℝ _ 1, by decide, by decide, ?_, ⟨1, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
    · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
    · norm_num [octo]
    · norm_num [octo]
    · intro F hF; simp at hF
  · exact ⟨skewForm, octo_unconstrained134⟩
  · refine ⟨xForm + yForm + (3 : ℝ) • (LinearMap.proj (2 : Fin 3)).toAffineMap - AffineMap.const ℝ _ 1, by decide, by decide, ?_, ⟨3, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
    · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
    · norm_num [octo]
    · norm_num [octo]
    · intro F hF; simp at hF
  · refine ⟨xForm - yForm, by decide, by decide, ?_, ⟨1, by decide, ?_⟩, ⟨2, by decide, ?_⟩, ?_⟩
    · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
    · norm_num [octo]
    · norm_num [octo]
    · intro F hF; simp at hF
  · refine ⟨xForm - (LinearMap.proj (2 : Fin 3)).toAffineMap, by decide, by decide, ?_, ⟨1, by decide, ?_⟩, ⟨3, by decide, ?_⟩, ?_⟩
    · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
    · norm_num [octo]
    · norm_num [octo]
    · intro F hF; simp at hF
  · refine ⟨yForm - (LinearMap.proj (2 : Fin 3)).toAffineMap, by decide, by decide, ?_, ⟨2, by decide, ?_⟩, ⟨3, by decide, ?_⟩, ?_⟩
    · intro i hi; fin_cases i <;> norm_num [octo, Fin.ext_iff] at *
    · norm_num [octo]
    · norm_num [octo]
    · intro F hF; simp at hF

/-- Control 4: six geometric splits, including 134, persist after deleting the inherited-facet test. -/
theorem admissibility_without_inherited_clause :
    Reached octo octoCell octoInh ∧ Terminal octo octoCell octoInh ∧
    (splitPairs (cellConfig octo octoCell octoCell_card)).card = 6 ∧
    sixUnconstrained.card = 6 ∧
    (∀ τ ∈ sixUnconstrained, AdmissibleSplit octo octoCell ∅ τ) ∧
    SplitWitness octo octoCell ∅ {1,3,4} skewForm ∧
    ¬ AdmissibleSplit octo octoCell octoInh {1,3,4} := by
  refine ⟨octo_reached, octo_terminal, ?_, by decide, sixUnconstrained_witnesses, octo_unconstrained134, octo_terminal {1,3,4}⟩
  rw [octo_cellConfig]
  exact tetraPlus_splits

def pent : Config 5 2 := ![![0,0], ![2,0], ![3,2], ![1,3], ![-1,2]]
def pentQ : Fin 5 → Fin 2 → ℚ := ![![0,0], ![2,0], ![3,2], ![1,3], ![-1,2]]
def pentForm1 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  (3 : ℝ) • (LinearMap.proj (1 : Fin 2)).toAffineMap - (2 : ℝ) • (LinearMap.proj (0 : Fin 2)).toAffineMap
def pentForm2 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (1 : Fin 2)).toAffineMap - AffineMap.const ℝ _ 2
@[simp] lemma pentForm1_apply (y : Fin 2 → ℝ) : pentForm1 y = 3*y 1 - 2*y 0 := rfl
@[simp] lemma pentForm2_apply (y : Fin 2 → ℝ) : pentForm2 y = y 1 - 2 := rfl

lemma pent_gp : GeneralPosition pent := by
  have hm : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → rationalOrient2 pentQ ![a,b,c] ≠ 0 := by decide +kernel
  convert gp_of_rational2 (by decide) pentQ hm using 1
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pent, pentQ]

lemma pent_split1 : SplitWitness pent Finset.univ ∅ {0,2} pentForm1 := by
  refine ⟨Finset.subset_univ _, by decide, ?_, ⟨3, by decide, ?_⟩, ⟨1, by decide, ?_⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [pent, Fin.ext_iff] at *
  · norm_num [pent]
  · norm_num [pent]
  · intro F hF; simp at hF

lemma pent_child1 : childPts pent Finset.univ {0,2} pentForm1 = {0,2,3,4} := by
  ext i; fin_cases i <;> norm_num [childPts, pent, Fin.ext_iff]

lemma pent_split2 : SplitWitness pent {0,2,3,4} {{0,2}} {2,4} pentForm2 := by
  refine ⟨by decide, by decide, ?_, ⟨3, by decide, ?_⟩, ⟨0, by decide, ?_⟩, ?_⟩
  · intro i hi; fin_cases i <;> norm_num [pent, Fin.ext_iff] at *
  · norm_num [pent]
  · norm_num [pent]
  · intro F hF
    obtain rfl := Finset.mem_singleton.mp hF
    have h := affine_nonzero_on_facet pent {0,2} (-pentForm2)
      (by intro i hi; fin_cases i <;> norm_num [pent, Fin.ext_iff] at *)
      (a := 0) (by simp) (by norm_num [pent])
    intro y hy
    exact neg_ne_zero.mp (h y hy)

lemma pent_child2 : childPts pent {0,2,3,4} {2,4} pentForm2 = {2,3,4} := by
  ext i; fin_cases i <;>
    simp only [childPts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      pentForm2_apply, pent] <;> norm_num

/-- Control 5: unfiltered inheritance retains 02 outside the child; the actual filter removes it. -/
theorem inheritance_without_filter :
    GeneralPosition pent ∧
    Reached pent {0,2,3,4} {{0,2}} ∧
    SplitWitness pent {0,2,3,4} {{0,2}} {2,4} pentForm2 ∧
    childPts pent {0,2,3,4} {2,4} pentForm2 = {2,3,4} ∧
    childInh pent {0,2,3,4} {{0,2}} {2,4} pentForm2 = {{2,4}} ∧
    ({0,2} : Finset (Fin 5)) ∈ (insert {2,4} {{0,2}} : Finset (Finset (Fin 5))) ∧
    ¬ ({0,2} : Finset (Fin 5)) ⊆ {2,3,4} ∧
    ¬ SupportingIn pent {2,3,4} {0,2} := by
  refine ⟨pent_gp, ?_, pent_split2, pent_child2, ?_, by decide, by decide, ?_⟩
  · have h := Reached.split (Reached.root (X := pent)) pent_split1
    simpa [pent_child1, childInh] using h
  · rw [childInh, pent_child2]; decide
  · intro h
    have hh : (0 : Fin 5) ∈ ({2,3,4} : Finset (Fin 5)) := h.1 (by simp)
    norm_num [Fin.ext_iff] at hh
end Laminar.Layer2aControls
