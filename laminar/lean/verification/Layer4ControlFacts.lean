/- SPDX-License-Identifier: Apache-2.0 -/
import verification.Layer4LocalControls
import verification.Layer4OctaControl
import verification.Layer4LineControl
import verification.Layer4SquareControl
noncomputable section
namespace Laminar.Layer4ControlFacts
open Laminar Laminar.Layer4Controls Laminar.CellFixtures Laminar.BisectionFixtures Laminar.Layer2bControls

theorem control1_verified : GeneralPosition tetraOut ∧ outInh.card = 3 ∧
    (∀ F ∈ outInh, F ⊆ ({0,1,2,3} : Finset (Fin 5)) ∧ F.card = 3) ∧
    AdmissibleSplit tetraOut Finset.univ outInh {1,2,3} ∧ ¬ Terminal tetraOut Finset.univ outInh ∧
    tetraOut 4 ∉ interior (convexHull ℝ (tetraOut '' (↑({0,1,2,3} : Finset (Fin 5)) : Set (Fin 5)))) := Laminar.Layer4Controls.control1_interior_needed

theorem control2_verified : GeneralPosition tetraPlus ∧
    (∀ τ, ¬ SeparatingIn tetraPlus Finset.univ τ) ∧ CoreEdge tetraPlus Finset.univ 0 1 ∧
    (∀ F ∈ twoInh, ¬ ((0 : Fin 5) ∈ F ∧ 1 ∈ F)) ∧
    AdmissibleSplit tetraPlus Finset.univ twoInh {2,3,4} ∧ ¬ Terminal tetraPlus Finset.univ twoInh := Laminar.Layer4Controls.control2_edge_cover_needed

theorem control3_verified : GeneralPosition bipyramid ∧
    SeparatingIn bipyramid Finset.univ {0,1,2} ∧
    (∀ a b, CoreEdge bipyramid Finset.univ a b → ∃ F ∈ bipInh, a ∈ F ∧ b ∈ F) ∧
    AdmissibleSplit bipyramid Finset.univ bipInh {0,1,2} ∧ ¬ Terminal bipyramid Finset.univ bipInh := Laminar.Layer4Controls.control3_no_separator_needed

theorem control4_verified : GeneralPosition octa6 ∧
    Stacking octa6 {0,1,2,4} {{0,1,2,4}} ∧
    (∀ T ∈ ({{0,1,2,4}} : Finset (Finset (Fin 6))),
      (interiorPts octa6 {0,1,2,4} T).Nonempty → hullFacetCount octa6 T ≤ 1) ∧
    ¬ (∃ T Sp, Tiling octa6 Finset.univ ∅ T Sp ∧ Fills octa6 Finset.univ T) := Laminar.Layer4Controls.control4_stacked_interior_needed

theorem control5_verified : GeneralPosition line3 ∧
    (∀ τ, ¬ SeparatingIn line3 Finset.univ τ) ∧
    (¬ ∃ (n : ℕ) (X : Config n 1) (e : Fin 3 ↪ Fin n) (T Sp : Finset (Finset (Fin n))),
      GeneralPosition X ∧ (∀ i, X (e i) = line3 i) ∧ Tiling X Finset.univ ∅ T Sp ∧
        Fills X Finset.univ T ∧ Finset.univ.map e ∈ T) ∧
    ∀ inh : Finset (Finset (Fin 3)), (∀ F ∈ inh, SupportingIn line3 Finset.univ F) →
      AdmissibleSplit line3 Finset.univ inh {1} ∧ ¬ Terminal line3 Finset.univ inh := Laminar.Layer4Controls.control5_dimension_needed

theorem control6_verified : GeneralPosition square5 ∧
    Stacking square5 {0,1,2,3} {{0,1,2},{0,2,3}} ∧
    (∀ a : Fin 5, a ∉ ({0,1,2,3} : Finset (Fin 5)) →
      ∃ T ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 5))),
        square5 a ∈ interior (convexHull ℝ (square5 '' (T : Set (Fin 5))))) ∧
    SeparatingIn square5 Finset.univ {1,3} ∧
    ¬ ∃ T ∈ ({{0,1,2},{0,2,3}} : Finset (Finset (Fin 5))), ({1,3} : Finset (Fin 5)) ⊆ T := Laminar.Layer4Controls.control6_separator_dimension_needed

end Laminar.Layer4ControlFacts
