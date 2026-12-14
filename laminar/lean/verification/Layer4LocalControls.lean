/- SPDX-License-Identifier: Apache-2.0 -/
import verification.Layer4ControlData
noncomputable section
namespace Laminar.Layer4Controls
open Laminar Laminar.CellFixtures Laminar.BisectionFixtures Laminar.SeparatorFixtures Laminar.FillFixtures
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

def outForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - axis 0 - axis 1 - axis 2
def outInh : Finset (Finset (Fin 5)) := {{0,1,2},{0,1,3},{0,2,3}}

lemma tetraOut_split : SplitWitness tetraOut Finset.univ outInh {1,2,3} outForm := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨0,by simp,by norm_num [outForm,axis,tetraOut]⟩,
    ⟨4,by simp,by norm_num [outForm,axis,tetraOut]⟩,?_⟩
  · intro i hi; fin_cases i <;> norm_num [outForm,axis,tetraOut,Fin.ext_iff] at *
  · intro F hF
    simp only [outInh,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl
    all_goals
      apply affine_nonzero_on_facet tetraOut _ outForm ?_ (a := 0) (by decide)
        (by norm_num [outForm,axis,tetraOut])
      intro i hi; fin_cases i <;> norm_num [outForm,axis,tetraOut,Fin.ext_iff] at *

lemma tetraOut_outside : tetraOut 4 ∉ convexHull ℝ
    (tetraOut '' (↑({0,1,2,3} : Finset (Fin 5)) : Set (Fin 5))) := by
  intro hh
  have hp := frozen_hull_nonneg tetraOut {0,1,2,3} outForm (by
    intro i hi; fin_cases i <;> norm_num [outForm,axis,tetraOut,Fin.ext_iff] at *) _ hh
  norm_num [outForm,axis,tetraOut] at hp

theorem control1_interior_needed : GeneralPosition tetraOut ∧ outInh.card = 3 ∧
    (∀ F ∈ outInh, F ⊆ ({0,1,2,3} : Finset (Fin 5)) ∧ F.card = 3) ∧
    AdmissibleSplit tetraOut Finset.univ outInh {1,2,3} ∧ ¬ Terminal tetraOut Finset.univ outInh ∧
    tetraOut 4 ∉ interior (convexHull ℝ (tetraOut '' (↑({0,1,2,3} : Finset (Fin 5)) : Set (Fin 5)))) := by
  refine ⟨tetraOut_gp,by decide,?_,⟨outForm,tetraOut_split⟩,
    fun ht => ht _ ⟨outForm,tetraOut_split⟩,fun hi => tetraOut_outside (interior_subset hi)⟩
  intro F hF
  simp only [outInh,Finset.mem_insert,Finset.mem_singleton] at hF
  rcases hF with rfl | rfl | rfl <;> constructor <;> decide

def twoInh : Finset (Finset (Fin 5)) := {{1,2,3},{0,2,3}}
def twoForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 - 3 • axis 0 - axis 1 - axis 2

lemma tetraPlus_split234 : SplitWitness tetraPlus Finset.univ twoInh {2,3,4} twoForm := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨0,by simp,by norm_num [twoForm,axis,tetraPlus]⟩,
    ⟨1,by simp,by norm_num [twoForm,axis,tetraPlus]⟩,?_⟩
  · intro i hi; fin_cases i <;> norm_num [twoForm,axis,tetraPlus,Fin.ext_iff] at *
  · intro F hF
    simp only [twoInh,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · have hn := affine_nonzero_on_facet tetraPlus {1,2,3} (-twoForm) (by
        intro i hi; fin_cases i <;> norm_num [twoForm,axis,tetraPlus,Fin.ext_iff] at *)
        (a := 1) (by decide) (by norm_num [twoForm,axis,tetraPlus])
      intro y hy hz
      apply hn y hy
      change -twoForm y = 0
      rw [hz]; norm_num
    · apply affine_nonzero_on_facet tetraPlus {0,2,3} twoForm ?_ (a := 0) (by decide)
        (by norm_num [twoForm,axis,tetraPlus])
      intro i hi; fin_cases i <;> norm_num [twoForm,axis,tetraPlus,Fin.ext_iff] at *

lemma tetraPlus_edge01 : CoreEdge tetraPlus Finset.univ 0 1 := by
  refine ⟨by simp,by simp,by decide,axis 1 + axis 2,?_,?_,?_⟩
  · norm_num [axis,tetraPlus]
  · norm_num [axis,tetraPlus]
  · intro i hi h0 h1; fin_cases i <;> norm_num [axis,tetraPlus,Fin.ext_iff] at *

theorem control2_edge_cover_needed : GeneralPosition tetraPlus ∧
    (∀ τ, ¬ SeparatingIn tetraPlus Finset.univ τ) ∧ CoreEdge tetraPlus Finset.univ 0 1 ∧
    (∀ F ∈ twoInh, ¬ ((0 : Fin 5) ∈ F ∧ 1 ∈ F)) ∧
    AdmissibleSplit tetraPlus Finset.univ twoInh {2,3,4} ∧ ¬ Terminal tetraPlus Finset.univ twoInh := by
  refine ⟨tetraPlus_gp,tetraPlus_no_separator,tetraPlus_edge01,?_,⟨twoForm,tetraPlus_split234⟩,
    fun ht => ht _ ⟨twoForm,tetraPlus_split234⟩⟩
  intro F hF
  simp only [twoInh,Finset.mem_insert,Finset.mem_singleton] at hF
  rcases hF with rfl | rfl <;> decide

def bipInh : Finset (Finset (Fin 5)) := {{0,1,3},{0,2,4},{1,2,3},{0,1,4}}

lemma bipyramid_no_edge34 : ¬ CoreEdge bipyramid Finset.univ 3 4 := by
  rintro ⟨_,_,_,g,h3,h4,hpos⟩
  have e0 := affine_value3 g (bipyramid 0)
  have e1 := affine_value3 g (bipyramid 1)
  have e2 := affine_value3 g (bipyramid 2)
  have e3 := affine_value3 g (bipyramid 3)
  have e4 := affine_value3 g (bipyramid 4)
  have h0 := hpos 0 (by simp) (by decide) (by decide)
  have h1 := hpos 1 (by simp) (by decide) (by decide)
  have h2 := hpos 2 (by simp) (by decide) (by decide)
  norm_num [bipyramid] at e0 e1 e2 e3 e4 h0 h1 h2 h3 h4
  linarith

lemma bipyramid_edge_cover : ∀ a b, CoreEdge bipyramid Finset.univ a b →
    ∃ F ∈ bipInh, a ∈ F ∧ b ∈ F := by
  intro a b hab
  have h34 : ¬ (a=3 ∧ b=4) := by rintro ⟨rfl,rfl⟩; exact bipyramid_no_edge34 hab
  have h43 : ¬ (a=4 ∧ b=3) := by
    rintro ⟨rfl,rfl⟩
    obtain ⟨ha,hb,hne,g,hga,hgb,hg⟩ := hab
    exact bipyramid_no_edge34 ⟨hb,ha,hne.symm,g,hgb,hga,fun c hc hc3 hc4 => hg c hc hc4 hc3⟩
  have hh : ∀ a b : Fin 5, a ≠ b → ¬ (a=3 ∧ b=4) → ¬ (a=4 ∧ b=3) →
      ∃ F ∈ bipInh, a ∈ F ∧ b ∈ F := by decide +kernel
  exact hh a b hab.2.2.1 h34 h43

lemma bipyramid_inherited_split : SplitWitness bipyramid Finset.univ bipInh {0,1,2} (axis 2) := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨3,by simp,by norm_num [axis,bipyramid]⟩,
    ⟨4,by simp,by norm_num [axis,bipyramid]⟩,?_⟩
  · intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *
  · intro F hF
    simp only [bipInh,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl
    · apply affine_nonzero_on_facet bipyramid _ (axis 2) ?_ (a := 3) (by decide) (by norm_num [axis,bipyramid])
      intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *
    · have hn := affine_nonzero_on_facet bipyramid {0,2,4} (-axis 2) (by
        intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *)
        (a := 4) (by decide) (by norm_num [axis,bipyramid])
      intro y hy hz; apply hn y hy; change -axis 2 y = 0; rw [hz]; norm_num
    · apply affine_nonzero_on_facet bipyramid _ (axis 2) ?_ (a := 3) (by decide) (by norm_num [axis,bipyramid])
      intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *
    · have hn := affine_nonzero_on_facet bipyramid {0,1,4} (-axis 2) (by
        intro i hi; fin_cases i <;> norm_num [axis,bipyramid,Fin.ext_iff] at *)
        (a := 4) (by decide) (by norm_num [axis,bipyramid])
      intro y hy hz; apply hn y hy; change -axis 2 y = 0; rw [hz]; norm_num

theorem control3_no_separator_needed : GeneralPosition bipyramid ∧
    SeparatingIn bipyramid Finset.univ {0,1,2} ∧
    (∀ a b, CoreEdge bipyramid Finset.univ a b → ∃ F ∈ bipInh, a ∈ F ∧ b ∈ F) ∧
    AdmissibleSplit bipyramid Finset.univ bipInh {0,1,2} ∧ ¬ Terminal bipyramid Finset.univ bipInh :=
  ⟨bipyramid_gp,bipyramid_separating,bipyramid_edge_cover,⟨axis 2,bipyramid_inherited_split⟩,
    fun ht => ht _ ⟨axis 2,bipyramid_inherited_split⟩⟩

end Laminar.Layer4Controls
