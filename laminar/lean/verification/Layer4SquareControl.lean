/- SPDX-License-Identifier: Apache-2.0 -/
import verification.Layer4ControlData
noncomputable section
open Classical
namespace Laminar.Layer4Controls
open Laminar
set_option maxHeartbeats 2000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four Matrix.vecHead Matrix.vecTail

lemma control_map_stacking {m n k : ℕ} (X : Config n k) (e : Fin m ↪ Fin n)
    {V : Finset (Fin m)} {K : Finset (Finset (Fin m))}
    (hK : Stacking (fun i => X (e i)) V K) : Stacking X (V.map e) (K.image (Finset.map e)) := by
  induction hK with
  | simplex hc => simpa using (Stacking.simplex (X := X) (S := Finset.map e _) (by simpa))
  | @stack S F K p h hp hb ih =>
    simpa only [Finset.map_insert,Finset.image_insert] using
      Stacking.stack ih (by simpa) ((frozen_map_beyond X e S F p).mpr hb)

lemma square5_stacking : Stacking square5 {0,1,2,3} {{0,1,2},{0,2,3}} := by
  have he : (fun i : Fin 4 => square5 (Fin.castSuccEmb i)) = Layer2bControls.square := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [square5,Layer2bControls.square]
  have hh := control_map_stacking square5 Fin.castSuccEmb
    (he.symm ▸ Layer3Controls.square_stacking02)
  convert hh using 1 <;> decide +kernel

lemma square5_inside : square5 4 ∈ interior
    (convexHull ℝ (square5 '' (↑({0,1,2} : Finset (Fin 5)) : Set (Fin 5)))) := by
  let U : Set (Fin 2 → ℝ) := {y | 0 < y 1 ∧ y 1 < y 0 ∧ y 0 < 1}
  have hopen : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const))
  have hsub : U ⊆ convexHull ℝ (square5 '' (↑({0,1,2} : Finset (Fin 5)) : Set (Fin 5))) := by
    intro y hy
    have hh := triple_mem_hull square5 {0,1,2} 0 1 2 (by decide) (by decide) (by decide)
      (1-y 0) (y 0-y 1) (y 1) (by linarith [hy.2.2]) (by linarith [hy.2.1]) hy.1.le (by ring)
    convert hh using 1
    ext i; fin_cases i <;> norm_num [square5] <;> ring
  apply interior_mono hsub
  rw [hopen.interior_eq]
  norm_num [U,square5]

lemma square5_interior_hypothesis : ∀ a : Fin 5, a ∉ ({0,1,2,3} : Finset (Fin 5)) →
    ∃ T ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 5))),
      square5 a ∈ interior (convexHull ℝ (square5 '' (T : Set (Fin 5)))) := by
  intro a ha
  fin_cases a <;> norm_num [Fin.ext_iff] at ha
  exact ⟨{0,1,2},by decide,square5_inside⟩

lemma square5_separator13 : SeparatingIn square5 Finset.univ {1,3} := by
  have he : (fun i : Fin 4 => square5 (Fin.castSuccEmb i)) = Layer2bControls.square := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [square5,Layer2bControls.square]
  have hs := (frozen_map_separating square5 Fin.castSuccEmb Finset.univ {1,3}).mpr
    (he.symm ▸ Layer2bControls.square_separators.2)
  have hlocal : SeparatingIn square5 {0,1,2,3} {1,3} := by convert hs using 1 <;> decide +kernel
  apply (frozen_separator_hull_iff square5 (by decide) square5_gp (Finset.subset_univ _) ?_ {1,3}).mpr hlocal
  intro a ha
  by_cases hav : a ∈ ({0,1,2,3} : Finset (Fin 5))
  · exact subset_convexHull ℝ _ (Set.mem_image_of_mem square5 hav)
  · obtain ⟨T,hT,hi⟩ := square5_interior_hypothesis a hav
    exact labels_hull_mono square5 (stacking_tile_subset square5 square5_stacking T hT) (interior_subset hi)

theorem control6_separator_dimension_needed : GeneralPosition square5 ∧
    Stacking square5 {0,1,2,3} {{0,1,2},{0,2,3}} ∧
    (∀ a : Fin 5, a ∉ ({0,1,2,3} : Finset (Fin 5)) →
      ∃ T ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 5))),
        square5 a ∈ interior (convexHull ℝ (square5 '' (T : Set (Fin 5))))) ∧
    SeparatingIn square5 Finset.univ {1,3} ∧
    ¬ ∃ T ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 5))), ({1,3} : Finset (Fin 5)) ⊆ T :=
  ⟨square5_gp,square5_stacking,square5_interior_hypothesis,square5_separator13,by decide +kernel⟩

end Laminar.Layer4Controls
