/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CoexistClassCount
import Laminar.CoexistPairCount
import Laminar.DiskCombinatorics

namespace Laminar.Layer6b3Controls

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tetra : Finset (Finset (Fin 4)) := {{0,1,2,3}}
def tetraColour (i : Fin 4) : Bool := decide (i ∈ ({0,1} : Finset (Fin 4)))

theorem tetra_stack : TetStack Finset.univ tetra := by
  have he : tetra = {Finset.univ} := by decide
  rw [he]
  exact TetStack.tile (by decide)

theorem X1 : Balanced tetra tetraColour ∧ Balanced tetra (fun i => !tetraColour i) ∧
    (fun i => !tetraColour i) ≠ tetraColour ∧
    ¬ Balanced tetra (fun i => tetraColour i ^^ !tetraColour i) := by unfold Balanced; decide

theorem X2 : Balanced tetra tetraColour ∧ tetraColour ≠ (fun i => !tetraColour i) ∧
    ¬ Balanced tetra (fun i => tetraColour i ^^ tetraColour i) := by unfold Balanced; decide

def splitTiles : Finset (Finset (Fin 7)) := {{0,1,2,3},{3,4,5,6}}
def splitColour₁ (i : Fin 7) : Bool := decide (i ∈ ({0,1,4,5} : Finset (Fin 7)))
def splitColour₂ (i : Fin 7) : Bool := decide (i ∈ ({0,1,4,6} : Finset (Fin 7)))

theorem X3 : Balanced splitTiles splitColour₁ ∧ Balanced splitTiles splitColour₂ ∧
    splitColour₂ ≠ splitColour₁ ∧ splitColour₂ ≠ (fun i => !splitColour₁ i) ∧
    ¬ Balanced splitTiles (fun i => splitColour₁ i ^^ splitColour₂ i) := by unfold Balanced; decide

theorem X3_not_stack : ¬ TetStack Finset.univ splitTiles := by
  intro h
  have hh := tetStack_card h
  have hc : splitTiles.card = 2 := by decide
  omega

def octaTiles : Finset (Finset (Fin 6)) := {{0,5,1,2},{0,5,2,3},{0,5,3,4},{0,5,4,1}}
def octaColour₁ (i : Fin 6) : Bool := decide (i ∈ ({0,1,3} : Finset (Fin 6)))
def octaColour₂ (i : Fin 6) : Bool := decide (i ∈ ({0,5} : Finset (Fin 6)))

theorem octa_finite : octaTiles.card = 4 ∧ Balanced octaTiles octaColour₁ ∧
    Balanced octaTiles octaColour₂ ∧ octaColour₂ ≠ octaColour₁ ∧
    octaColour₂ ≠ (fun i => !octaColour₁ i) ∧ Thin octaTiles octaColour₁ ∧
    Thin octaTiles (fun i => octaColour₁ i ^^ octaColour₂ i) := by unfold Balanced Thin; decide

theorem octa_not_stack : ¬ TetStack Finset.univ octaTiles := by
  intro h
  have hh := tetStack_card h
  have hc := octa_finite.1
  omega

theorem octa_no_realization : ¬ ∃ X : Config 6 3, Realizes X octaTiles := by
  rintro ⟨X, hX⟩
  exact octa_not_stack (tetStack_of_stacking X hX.1 hX.2)

theorem P5 : Thin octaTiles (fun i => octaColour₁ i ^^ octaColour₂ i) ∧
    ¬ ∃ X : Config 6 3, Realizes X octaTiles ∧ Separable X octaColour₁ ∧ Separable X octaColour₂ := by
  refine ⟨octa_finite.2.2.2.2.2.2, ?_⟩
  rintro ⟨X, hX, _⟩
  exact octa_no_realization ⟨X, hX⟩

theorem T1 : (∃ c, Balanced octaTiles c ∧ Thin octaTiles c) ∧ ¬ TwoSections octaTiles := by
  refine ⟨⟨octaColour₁, octa_finite.2.1, octa_finite.2.2.2.2.2.1⟩, ?_⟩
  rintro ⟨X, hX, _⟩
  exact octa_no_realization ⟨X, hX⟩

def bipyramid : Finset (Finset (Fin 5)) := {{0,1,2,3},{0,1,2,4}}
def bipyramidColour (i : Fin 5) : Bool := decide (i ∈ ({0,1} : Finset (Fin 5)))

theorem bipyramid_stack : TetStack Finset.univ bipyramid := by
  have ht : TetStack ({0,1,2,3} : Finset (Fin 5)) {{0,1,2,3}} := TetStack.tile (by decide)
  have hs := TetStack.stack (F := ({0,1,2} : Finset (Fin 5))) (p := 4) ht (by decide) (by decide)
    (show ∃! T, T ∈ ({{0,1,2,3}} : Finset (Finset (Fin 5))) ∧ ({0,1,2} : Finset (Fin 5)) ⊆ T by
      refine ⟨{0,1,2,3}, ⟨by simp, by decide⟩, ?_⟩
      intro T hT; simpa using hT.1)
  convert hs using 1 <;> decide

theorem bipyramid_thin : Balanced bipyramid bipyramidColour ∧ Thin bipyramid bipyramidColour := by
  unfold Balanced Thin; decide

theorem five_orbit {K : Finset (Finset (Fin 5))} (hK : TetStack Finset.univ K) :
    colourFillOrbit K = colourFillOrbit bipyramid := by
  classical
  obtain ⟨H,d,v,hH,hd,hv,_,hKeq⟩ := section_tetStack_five hK (by decide)
  obtain ⟨a,b,c,hab,hac,hbc,hHeq⟩ := Finset.card_eq_three.mp hH
  have hd' : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [hHeq] using hd
  have hv' : v ≠ d ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by simpa [hHeq] using hv
  let e : Fin 5 → Fin 5 := ![a,b,c,d,v]
  have hi : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [e] at hij ⊢ <;> aesop
  let σ := Equiv.ofBijective e ⟨hi, Finite.surjective_of_injective hi⟩
  apply Eq.symm
  apply (colourFillOrbit_eq_iff bipyramid K).mpr
  refine ⟨σ, ?_⟩
  rw [hKeq, hHeq]
  simp [relabelTiles, bipyramid, σ, e, Finset.map_insert, Finset.map_singleton]
  ext T
  simp only [Finset.mem_insert, Finset.mem_singleton]
  change (T = {a,b,c,d} ∨ T = {a,b,c,v}) ↔ (T = {d,a,b,c} ∨ T = {v,a,b,c})
  have h₁ : ({a,b,c,d} : Finset (Fin 5)) = {d,a,b,c} := by ext i; simp; tauto
  have h₂ : ({a,b,c,v} : Finset (Fin 5)) = {v,a,b,c} := by ext i; simp; tauto
  rw [h₁,h₂]

theorem N1_four : (fillClasses 4 fun K => TwoSections K).ncard = 1 := by
  have ht : Balanced tetra tetraColour ∧ Thin tetra tetraColour := by unfold Balanced Thin; decide
  have hs := (twoSections_iff_exists_thin tetra_stack).mpr ⟨tetraColour, ht⟩
  have he : fillClasses 4 (fun K => TwoSections K) = {colourFillOrbit tetra} := by
    ext O
    constructor
    · rintro ⟨K,hK,_,rfl⟩
      have hKeq := section_tetStack_four hK (by decide)
      have htetra : tetra = {Finset.univ} := by decide
      rw [hKeq, ← htetra]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨tetra,tetra_stack,hs,rfl⟩
  rw [he, Set.ncard_singleton]

theorem N1_five : (fillClasses 5 fun K => TwoSections K).ncard = 1 := by
  have hs := (twoSections_iff_exists_thin bipyramid_stack).mpr ⟨bipyramidColour,bipyramid_thin⟩
  have he : fillClasses 5 (fun K => TwoSections K) = {colourFillOrbit bipyramid} := by
    ext O
    constructor
    · rintro ⟨K,hK,_,rfl⟩
      exact Set.mem_singleton_iff.mpr (five_orbit hK)
    · rintro rfl
      exact ⟨bipyramid,bipyramid_stack,hs,rfl⟩
  rw [he, Set.ncard_singleton]

/-- Natural subtraction makes the unguarded expression two at both excluded sizes. -/
theorem N1_arithmetic :
    (2 ^ (4 - 7) + 2 ^ ((4 - 5) / 2 - 1) : ℕ) = 2 ∧
    (2 ^ (5 - 7) + 2 ^ ((5 - 5) / 2 - 1) : ℕ) = 2 := by norm_num

theorem N2 : (fillClasses 6 fun K => TwoSections K).ncard = 1 ∧
    (2 ^ (6 - 7) + 2 ^ ((6 - 5) / 2 - 1) : ℕ) = 2 := by
  constructor
  · simpa using twoSections_fill_classes_ncard (n := 6) (by omega)
  · norm_num

end Laminar.Layer6b3Controls
