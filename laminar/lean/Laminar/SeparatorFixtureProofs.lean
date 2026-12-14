/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.SeparatorFixtures
import Laminar.SeparatorCertificates
import Laminar.BisectionRational
noncomputable section
namespace Laminar.SeparatorFixtures
open Laminar Laminar.BisectionFixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def stack6Q : Fin 6 → Fin 3 → ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, -1], ![1/5, -1/20, 1/2]]

lemma stack6Q_minors : ∀ a b c d : Fin 6,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Laminar.Fixtures.rationalOrient stack6Q ![a,b,c,d] ≠ 0 := by decide +kernel

theorem stack6_gp : GeneralPosition stack6 := by
  convert gp_of_rational3 (by decide) stack6Q stack6Q_minors using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [stack6, stack6Q]

def axis (j : Fin 3) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj j).toAffineMap

lemma stack6_vertices (a : Fin 6) (ha : a ∈ ({0,1,2,3} : Finset (Fin 6))) :
    stack6 a ∉ convexHull ℝ (stack6 '' (↑(Finset.univ.erase a) : Set (Fin 6))) := by
  fin_cases a <;> norm_num [Fin.ext_iff] at ha
  · apply vertex_of_strict_form stack6 Finset.univ 0 (axis 0 + axis 1 + (1/10 : ℝ) • axis 2)
    intro b hb hba; fin_cases b <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · apply vertex_of_strict_form stack6 Finset.univ 1 (-axis 0)
    intro b hb hba; fin_cases b <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · apply vertex_of_strict_form stack6 Finset.univ 2 (-axis 1)
    intro b hb hba; fin_cases b <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · apply vertex_of_strict_form stack6 Finset.univ 3 (-axis 2)
    intro b hb hba; fin_cases b <;> norm_num [axis, stack6, Fin.ext_iff] at *

lemma stack6_section012 :
    convexHull ℝ (stack6 '' (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))) ∩ {y | axis 2 y = 0} =
      convexHull ℝ (stack6 '' (↑({0,1,2} : Finset (Fin 6)) : Set (Fin 6))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hz⟩
    have hx := hull_nonneg_form stack6 Finset.univ (axis 0)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    have hyy := hull_nonneg_form stack6 Finset.univ (axis 1 + (1/10 : ℝ) • axis 2)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    have hsum := hull_nonneg_form stack6 Finset.univ (AffineMap.const ℝ _ 1 - axis 0 - axis 1)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    change y 2 = 0 at hz
    change 0 ≤ y 0 at hx
    change 0 ≤ y 1 + 1/10 * y 2 at hyy
    change 0 ≤ 1 - y 0 - y 1 at hsum
    have h := triple_mem_hull stack6 {0,1,2} 0 1 2 (by decide) (by decide) (by decide)
      (1-y 0-y 1) (y 0) (y 1) hsum hx (by linarith) (by ring)
    convert h using 1
    ext j; fin_cases j <;> simp [stack6, hz]
  · intro y hy
    exact ⟨labels_hull_mono stack6 (Finset.subset_univ _) hy,
      hull_form_zero stack6 {0,1,2} (axis 2)
        (by intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *) y hy⟩

lemma stack6_section013 :
    convexHull ℝ (stack6 '' (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6))) ∩ {y | axis 1 y = 0} =
      convexHull ℝ (stack6 '' (↑({0,1,3} : Finset (Fin 6)) : Set (Fin 6))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hz⟩
    have hx := hull_nonneg_form stack6 Finset.univ (axis 0)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    have hzz := hull_nonneg_form stack6 Finset.univ (axis 2 + (5 : ℝ) • axis 1)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    have hsum := hull_nonneg_form stack6 Finset.univ (AffineMap.const ℝ _ 1 - axis 0 - axis 2)
      (by intro i hi; fin_cases i <;> norm_num [axis, stack6]) y hy
    change y 1 = 0 at hz
    change 0 ≤ y 0 at hx
    change 0 ≤ y 2 + 5 * y 1 at hzz
    change 0 ≤ 1 - y 0 - y 2 at hsum
    have h := triple_mem_hull stack6 {0,1,3} 0 1 3 (by decide) (by decide) (by decide)
      (1-y 0-y 2) (y 0) (y 2) hsum hx (by linarith) (by ring)
    convert h using 1
    ext j; fin_cases j <;> simp [stack6, hz]
  · intro y hy
    exact ⟨labels_hull_mono stack6 (Finset.subset_univ _) hy,
      hull_form_zero stack6 {0,1,3} (axis 1)
        (by intro i hi; fin_cases i <;> norm_num [axis, stack6, Fin.ext_iff] at *) y hy⟩

theorem stack6_separating :
    SeparatingIn stack6 Finset.univ {0, 1, 2} ∧ SeparatingIn stack6 Finset.univ {0, 1, 3} := by
  constructor
  · refine ⟨Finset.subset_univ _, by decide, ?_, axis 2, ?_, ⟨3, by simp, by norm_num [axis, stack6]⟩,
      ⟨4, by simp, by norm_num [axis, stack6]⟩, stack6_section012⟩
    · intro a ha; exact stack6_vertices a ((by decide : ({0,1,2} : Finset (Fin 6)) ⊆ {0,1,2,3}) ha)
    · intro a ha; fin_cases a <;> norm_num [axis, stack6, Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _, by decide, ?_, axis 1, ?_, ⟨2, by simp, by norm_num [axis, stack6]⟩,
      ⟨5, by simp, by norm_num [axis, stack6]⟩, stack6_section013⟩
    · intro a ha; exact stack6_vertices a ((by decide : ({0,1,3} : Finset (Fin 6)) ⊆ {0,1,2,3}) ha)
    · intro a ha; fin_cases a <;> norm_num [axis, stack6, Fin.ext_iff] at *
lemma bipyramid_vertices (a : Fin 5) (ha : a ∈ ({0,1,2,3} : Finset (Fin 5))) :
    bipyramid a ∉ convexHull ℝ (bipyramid '' (↑(Finset.univ.erase a) : Set (Fin 5))) := by
  fin_cases a <;> norm_num [Fin.ext_iff] at ha
  · apply vertex_of_strict_form bipyramid Finset.univ 0 (axis 0 + axis 1 + (1/10 : ℝ) • axis 2)
    intro b hb hba; fin_cases b <;> norm_num [axis, bipyramid, Fin.ext_iff] at *
  · apply vertex_of_strict_form bipyramid Finset.univ 1 (-axis 0)
    intro b hb hba; fin_cases b <;> norm_num [axis, bipyramid, Fin.ext_iff] at *
  · apply vertex_of_strict_form bipyramid Finset.univ 2 (-axis 1)
    intro b hb hba; fin_cases b <;> norm_num [axis, bipyramid, Fin.ext_iff] at *
  · apply vertex_of_strict_form bipyramid Finset.univ 3 (-axis 2)
    intro b hb hba; fin_cases b <;> norm_num [axis, bipyramid, Fin.ext_iff] at *

lemma bipyramid_section012 :
    convexHull ℝ (bipyramid '' (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))) ∩ {y | axis 2 y = 0} =
      convexHull ℝ (bipyramid '' (↑({0,1,2} : Finset (Fin 5)) : Set (Fin 5))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hz⟩
    have hx := hull_nonneg_form bipyramid Finset.univ (axis 0)
      (by intro i hi; fin_cases i <;> norm_num [axis, bipyramid]) y hy
    have hyy := hull_nonneg_form bipyramid Finset.univ (axis 1 + (1/10 : ℝ) • axis 2)
      (by intro i hi; fin_cases i <;> norm_num [axis, bipyramid]) y hy
    have hsum := hull_nonneg_form bipyramid Finset.univ (AffineMap.const ℝ _ 1 - axis 0 - axis 1)
      (by intro i hi; fin_cases i <;> norm_num [axis, bipyramid]) y hy
    change y 2 = 0 at hz
    change 0 ≤ y 0 at hx
    change 0 ≤ y 1 + 1/10 * y 2 at hyy
    change 0 ≤ 1 - y 0 - y 1 at hsum
    have h := triple_mem_hull bipyramid {0,1,2} 0 1 2 (by decide) (by decide) (by decide)
      (1-y 0-y 1) (y 0) (y 1) hsum hx (by linarith) (by ring)
    convert h using 1
    ext j; fin_cases j <;> simp [bipyramid, hz]
  · intro y hy
    exact ⟨labels_hull_mono bipyramid (Finset.subset_univ _) hy,
      hull_form_zero bipyramid {0,1,2} (axis 2)
        (by intro i hi; fin_cases i <;> norm_num [axis, bipyramid, Fin.ext_iff] at *) y hy⟩


theorem bipyramid_separating : SeparatingIn bipyramid Finset.univ {0, 1, 2} := by
  refine ⟨Finset.subset_univ _, by decide, ?_, axis 2, ?_, ⟨3, by simp, by norm_num [axis, bipyramid]⟩,
    ⟨4, by simp, by norm_num [axis, bipyramid]⟩, bipyramid_section012⟩
  · intro a ha; exact bipyramid_vertices a ((by decide : ({0,1,2} : Finset (Fin 5)) ⊆ {0,1,2,3}) ha)
  · intro a ha; fin_cases a <;> norm_num [axis, bipyramid, Fin.ext_iff] at *

end Laminar.SeparatorFixtures
