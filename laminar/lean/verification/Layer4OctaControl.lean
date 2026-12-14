/- SPDX-License-Identifier: Apache-2.0 -/
import verification.Layer4ControlData
noncomputable section
open Classical
namespace Laminar.Layer4Controls
open Laminar Laminar.FrozenFixtures Laminar.SeparatorFixtures
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

def octaEmbed : Fin 6 ↪ Fin 10 := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,
  fun a b he => Fin.ext (congrArg (fun i : Fin 10 => i.val) he)⟩
def octaInh6 : Finset (Finset (Fin 6)) := {{0,2,4},{0,3,5},{1,2,5},{1,3,4}}

lemma octa6_core_terminal : Terminal octa6 Finset.univ octaInh6 := by
  have he : (fun i => octa4 (octaEmbed i)) = octa6 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcore : (Finset.univ : Finset (Fin 6)).map octaEmbed = octaCore := by decide +kernel
  have hinh : octaInh6.image (Finset.map octaEmbed) = octa4Splits := by decide +kernel
  intro τ ⟨g,hw⟩
  have hh := (frozen_map_witness octa4 octaEmbed Finset.univ τ octaInh6 g).mpr (he.symm ▸ hw)
  exact octa4_core_terminal (τ.map octaEmbed) ⟨g,by simpa only [hcore,hinh] using hh⟩

lemma octa6_inh_supporting : ∀ F ∈ octaInh6, SupportingIn octa6 Finset.univ F := by
  intro F hF
  simp only [octaInh6,Finset.mem_insert,Finset.mem_singleton] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine ⟨Finset.subset_univ _,by decide,octa46Form,?_,?_⟩
    · intro i hi; fin_cases i <;> norm_num [octa46Form,axis,octa6,Fin.ext_iff] at *
    · intro i hi hn; fin_cases i <;> norm_num [octa46Form,axis,octa6,Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _,by decide,octa47Form,?_,?_⟩
    · intro i hi; fin_cases i <;> norm_num [octa47Form,axis,octa6,Fin.ext_iff] at *
    · intro i hi hn; fin_cases i <;> norm_num [octa47Form,axis,octa6,Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _,by decide,octa48Form,?_,?_⟩
    · intro i hi; fin_cases i <;> norm_num [octa48Form,axis,octa6,Fin.ext_iff] at *
    · intro i hi hn; fin_cases i <;> norm_num [octa48Form,axis,octa6,Fin.ext_iff] at *
  · refine ⟨Finset.subset_univ _,by decide,octa49Form,?_,?_⟩
    · intro i hi; fin_cases i <;> norm_num [octa49Form,axis,octa6,Fin.ext_iff] at *
    · intro i hi hn; fin_cases i <;> norm_num [octa49Form,axis,octa6,Fin.ext_iff] at *

lemma octa6_no_separator : ∀ τ, ¬ SeparatingIn octa6 Finset.univ τ := by
  intro τ hs
  obtain ⟨g,hz,hp,hn,hsec⟩ := hs.2.2.2
  have hw : SplitWitness octa6 Finset.univ ∅ τ g := ⟨hs.1,hs.2.1,hz,hp,hn,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  apply octa6_core_terminal τ
  exact ⟨g,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,
    fun F hF => section_avoids_supporting octa6 octa6_gp hw hsec (octa6_inh_supporting F hF)⟩

def octaSplitForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 16 + 6 • axis 0 + 32 • axis 1 + 171 • axis 2
def octaOtherForm : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 88 + 33 • axis 0 + 176 • axis 1 + 18 • axis 2

lemma octa6_split012 : SplitWitness octa6 Finset.univ ∅ {0,1,2} octaSplitForm := by
  refine ⟨Finset.subset_univ _,by decide,?_,⟨4,by simp,by norm_num [octaSplitForm,axis,octa6]⟩,
    ⟨5,by simp,by norm_num [octaSplitForm,axis,octa6]⟩,by intro F hF; exact False.elim (Finset.notMem_empty _ hF)⟩
  intro i hi; fin_cases i <;> norm_num [octaSplitForm,axis,octa6,Fin.ext_iff] at *

lemma octa6_no_fill : ¬ ∃ T Sp, Tiling octa6 Finset.univ ∅ T Sp ∧ Fills octa6 Finset.univ T := by
  intro hf
  have ht := (fill_iff_pieces_terminal octa6 (by decide) octa6_gp).mp hf Finset.univ ∅
    ⟨SepReached.root,octa6_no_separator⟩
  exact ht _ ⟨octaSplitForm,octa6_split012⟩

lemma octa6_outside3 : octa6 3 ∉ convexHull ℝ
    (octa6 '' (↑({0,1,2,4} : Finset (Fin 6)) : Set (Fin 6))) := by
  intro hh
  have hp := frozen_hull_nonneg octa6 {0,1,2,4} octaOtherForm (by
    intro i hi; fin_cases i <;> norm_num [octaOtherForm,axis,octa6,Fin.ext_iff] at *) _ hh
  norm_num [octaOtherForm,axis,octa6] at hp

lemma octa6_outside5 : octa6 5 ∉ convexHull ℝ
    (octa6 '' (↑({0,1,2,4} : Finset (Fin 6)) : Set (Fin 6))) := by
  intro hh
  have hp := frozen_hull_nonneg octa6 {0,1,2,4} octaSplitForm (by
    intro i hi; fin_cases i <;> norm_num [octaSplitForm,axis,octa6,Fin.ext_iff] at *) _ hh
  norm_num [octaSplitForm,axis,octa6] at hp

lemma octa6_interiorPts_empty : interiorPts octa6 {0,1,2,4} {0,1,2,4} = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨_,hna,hi⟩ := Finset.mem_filter.mp ha
  have hh := interior_subset hi
  fin_cases a <;> norm_num [Fin.ext_iff] at hna
  · exact octa6_outside3 hh
  · exact octa6_outside5 hh

theorem control4_stacked_interior_needed : GeneralPosition octa6 ∧
    Stacking octa6 {0,1,2,4} {{0,1,2,4}} ∧
    (∀ T ∈ ({{0,1,2,4}} : Finset (Finset (Fin 6))),
      (interiorPts octa6 {0,1,2,4} T).Nonempty → hullFacetCount octa6 T ≤ 1) ∧
    ¬ (∃ T Sp, Tiling octa6 Finset.univ ∅ T Sp ∧ Fills octa6 Finset.univ T) := by
  refine ⟨octa6_gp,Stacking.simplex (by decide),?_,octa6_no_fill⟩
  intro T hT hne
  have he : T = {0,1,2,4} := Finset.mem_singleton.mp hT
  subst T
  rw [octa6_interiorPts_empty] at hne
  exact False.elim (Finset.not_nonempty_empty hne)

end Laminar.Layer4Controls
