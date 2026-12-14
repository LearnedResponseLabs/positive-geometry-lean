/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsFixtures
import Laminar.FormsPositive
import Laminar.FormsResidue
import Laminar.CellFixtureProofs
noncomputable section
open scoped Matrix
open Finset
namespace Laminar.FormsControls
open Laminar
set_option maxRecDepth 65536
set_option maxHeartbeats 0
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

lemma simplex_comp_cast {n k : ℕ} (X : Fin n → Fin k → ℚ) (s : Fin (k + 1) → Fin n) (x : Fin k → ℚ) :
    simplexForm ((fun i j => (X i j : ℝ)) ∘ s) (fun j => (x j : ℝ)) = (formsSimplexQ (X ∘ s) x : ℝ) :=
  forms_simplex_cast (X ∘ s) x

lemma signed_comp_cast {n k : ℕ} (X : Fin n → Fin k → ℚ) (s : Fin (k + 1) → Fin n) (x : Fin k → ℚ) :
    signedForm ((fun i j => (X i j : ℝ)) ∘ s) (fun j => (x j : ℝ)) = (formsSignedQ (X ∘ s) x : ℝ) :=
  forms_signed_cast (X ∘ s) x

lemma tetra_cast : CellFixtures.tetraPlus = fun i j => (CellFixtures.tetraPlusQ i j : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [CellFixtures.tetraPlus, CellFixtures.tetraPlusQ]

lemma tetra_point_cast : (![1,2,3] : Fin 3 → ℝ) = fun j => ((![1,2,3] : Fin 3 → ℚ) j : ℝ) := by
  ext j; fin_cases j <;> norm_num

lemma detQ_three (y : Fin 4 → Fin 3 → ℚ) : (formsHomogQ y).det = Fixtures.rationalOrient y id := by
  apply Rat.cast_injective (α := ℝ)
  calc
    _ = (homog (fun i j => (y i j : ℝ))).det := (forms_det_cast y).symm
    _ = orient (fun i j => (y i j : ℝ)) id := rfl
    _ = _ := Fixtures.orient_cast y id

lemma tetra_generic : Generic CellFixtures.tetraPlus ![1,2,3] := by
  rw [tetra_cast, tetra_point_cast]
  apply forms_generic_cast
  simp_rw [detQ_three]
  decide +kernel

lemma tetra_negative_minor : orient CellFixtures.tetraPlus ![0,1,3,4] = -1/5 := by
  rw [tetra_cast, Fixtures.orient_cast]
  have h : Fixtures.rationalOrient CellFixtures.tetraPlusQ ![0,1,3,4] = -1/5 := by decide +kernel
  rw [h]
  norm_num

lemma tetra_not_positive : ¬ AllPositive CellFixtures.tetraPlus := by
  intro h
  have := h ![0,1,3,4] (by decide)
  rw [tetra_negative_minor] at this
  norm_num at this

lemma positive_hypothesis_values :
    unionForm CellFixtures.tetraPlus (positiveTiles 1) ![1,2,3] = -20/231 ∧
    unionForm CellFixtures.tetraPlus {{1,2,3,4},{0,1,3,4},{0,1,2,3}} ![1,2,3] = 23/1155 := by
  rw [(forms_five_families _ _).1, (forms_five_families _ _).2, tetra_cast, tetra_point_cast]
  simp_rw [simplex_comp_cast]
  have hp : formsSimplexQ (CellFixtures.tetraPlusQ ∘ (1 : Fin 5).succAbove) ![1,2,3] +
      formsSimplexQ (CellFixtures.tetraPlusQ ∘ (3 : Fin 5).succAbove) ![1,2,3] = -20/231 := by decide +kernel
  have hn : formsSimplexQ (CellFixtures.tetraPlusQ ∘ (0 : Fin 5).succAbove) ![1,2,3] +
      formsSimplexQ (CellFixtures.tetraPlusQ ∘ (2 : Fin 5).succAbove) ![1,2,3] +
      formsSimplexQ (CellFixtures.tetraPlusQ ∘ (4 : Fin 5).succAbove) ![1,2,3] = 23/1155 := by decide +kernel
  constructor
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hp
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hn

theorem control_allPositive_needed :
    GeneralPosition CellFixtures.tetraPlus ∧ Generic CellFixtures.tetraPlus ![1,2,3] ∧
    ¬ AllPositive CellFixtures.tetraPlus ∧
    unionForm CellFixtures.tetraPlus (positiveTiles 1) ![1,2,3] ≠
      unionForm CellFixtures.tetraPlus {{1,2,3,4},{0,1,3,4},{0,1,2,3}} ![1,2,3] := by
  refine ⟨CellFixtures.tetraPlus_gp, tetra_generic, tetra_not_positive, ?_⟩
  rw [positive_hypothesis_values.1, positive_hypothesis_values.2]
  norm_num

def squareQ : Fin 4 → Fin 2 → ℚ := ![![0,0], ![1,0], ![0,1], ![1,1]]
def square : Config 4 2 := fun i j => (squareQ i j : ℝ)
def wallPointQ : Fin 2 → ℚ := ![1/3,1/3]
def genericPointQ : Fin 2 → ℚ := ![1/3,1/5]
def wallPoint : Fin 2 → ℝ := fun j => (wallPointQ j : ℝ)
def genericPoint : Fin 2 → ℝ := fun j => (genericPointQ j : ℝ)

lemma square_gp : GeneralPosition square := by
  apply forms_gp_cast squareQ (by decide)
  decide +kernel

lemma square_generic : Generic square genericPoint := by
  apply forms_generic_cast
  decide +kernel

lemma circuit_cast {k : ℕ} (X : Fin (k + 2) → Fin k → ℚ) (i : Fin (k + 2)) :
    cellCircuit (fun a b => (X a b : ℝ)) i = ((-1 : ℚ) ^ (i : ℕ) * (formsHomogQ (X ∘ i.succAbove)).det : ℚ) := by
  unfold cellCircuit circuitCoeff orient
  change (-1 : ℝ) ^ (i : ℕ) * (homog (fun a b => ((X ∘ i.succAbove) a b : ℝ))).det = _
  rw [forms_det_cast]
  push_cast
  rfl

lemma square_sides : posSide square = {1,2} ∧ negSide square = {0,3} := by
  have hcQ : (fun i : Fin 4 => (-1 : ℚ) ^ (i : ℕ) * (formsHomogQ (squareQ ∘ i.succAbove)).det) =
      ![-1,1,1,-1] := by decide +kernel
  have hc : cellCircuit square = ![-1,1,1,-1] := by
    ext i
    change cellCircuit (fun a b => (squareQ a b : ℝ)) i = _
    rw [circuit_cast]
    change (((fun i : Fin 4 => (-1 : ℚ) ^ (i : ℕ) * (formsHomogQ (squareQ ∘ i.succAbove)).det) i : ℚ) : ℝ) = _
    rw [hcQ]
    fin_cases i <;> norm_num
  constructor <;> ext i <;> fin_cases i <;> norm_num [posSide, negSide, hc, Fin.ext_iff]

lemma square_not_generic : ¬ Generic square wallPoint := by
  intro h
  have h0 := h ![0,3] (by decide)
  change (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ)
    (fun i j => ((squareQ ∘ ![0,3]) i j : ℝ)) (fun j => (wallPointQ j : ℝ)))).det ≠ 0 at h0
  rw [forms_snoc_cast, forms_det_cast] at h0
  have hQ : (formsHomogQ (Fin.snoc (α := fun _ => Fin 2 → ℚ) (squareQ ∘ ![0,3]) wallPointQ)).det = 0 := by decide +kernel
  simp [hQ] at h0

lemma square_wall_values :
    (∑ j ∈ posSide square, simplexForm (square ∘ j.succAbove) wallPoint) = 0 ∧
    (∑ j ∈ negSide square, simplexForm (square ∘ j.succAbove) wallPoint) = 81/4 := by
  simp only [square_sides.1, square_sides.2]
  norm_num [Finset.sum_insert, Fin.ext_iff]
  have hcast (s : Fin 3 → Fin 4) : simplexForm (square ∘ s) wallPoint =
      (formsSimplexQ (squareQ ∘ s) wallPointQ : ℝ) := simplex_comp_cast squareQ s wallPointQ
  simp_rw [hcast]
  have hp : formsSimplexQ (squareQ ∘ (1 : Fin 4).succAbove) wallPointQ +
      formsSimplexQ (squareQ ∘ (2 : Fin 4).succAbove) wallPointQ = 0 := by decide +kernel
  have hn : formsSimplexQ (squareQ ∘ (0 : Fin 4).succAbove) wallPointQ +
      formsSimplexQ (squareQ ∘ (3 : Fin 4).succAbove) wallPointQ = 81/4 := by decide +kernel
  constructor
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hp
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hn

lemma square_generic_values :
    (∑ j ∈ posSide square, simplexForm (square ∘ j.succAbove) genericPoint) = 225/8 ∧
    (∑ j ∈ negSide square, simplexForm (square ∘ j.succAbove) genericPoint) = 225/8 := by
  simp only [square_sides.1, square_sides.2]
  norm_num [Finset.sum_insert, Fin.ext_iff]
  have hcast (s : Fin 3 → Fin 4) : simplexForm (square ∘ s) genericPoint =
      (formsSimplexQ (squareQ ∘ s) genericPointQ : ℝ) := simplex_comp_cast squareQ s genericPointQ
  simp_rw [hcast]
  have hp : formsSimplexQ (squareQ ∘ (1 : Fin 4).succAbove) genericPointQ +
      formsSimplexQ (squareQ ∘ (2 : Fin 4).succAbove) genericPointQ = 225/8 := by decide +kernel
  have hn : formsSimplexQ (squareQ ∘ (0 : Fin 4).succAbove) genericPointQ +
      formsSimplexQ (squareQ ∘ (3 : Fin 4).succAbove) genericPointQ = 225/8 := by decide +kernel
  constructor
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hp
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hn

lemma square_signed_values :
    (∑ j ∈ posSide square, signedForm (square ∘ j.succAbove) genericPoint) = 675/8 ∧
    (∑ j ∈ negSide square, signedForm (square ∘ j.succAbove) genericPoint) = 2025/56 := by
  simp only [square_sides.1, square_sides.2]
  norm_num [Finset.sum_insert, Fin.ext_iff]
  have hcast (s : Fin 3 → Fin 4) : signedForm (square ∘ s) genericPoint =
      (formsSignedQ (squareQ ∘ s) genericPointQ : ℝ) := signed_comp_cast squareQ s genericPointQ
  simp_rw [hcast]
  have hp : formsSignedQ (squareQ ∘ (1 : Fin 4).succAbove) genericPointQ +
      formsSignedQ (squareQ ∘ (2 : Fin 4).succAbove) genericPointQ = 675/8 := by decide +kernel
  have hn : formsSignedQ (squareQ ∘ (0 : Fin 4).succAbove) genericPointQ +
      formsSignedQ (squareQ ∘ (3 : Fin 4).succAbove) genericPointQ = 2025/56 := by decide +kernel
  constructor
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hp
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) hn

theorem control_Generic_needed : GeneralPosition square ∧ ¬ Generic square wallPoint ∧
    (∑ j ∈ posSide square, simplexForm (square ∘ j.succAbove) wallPoint) ≠
      (∑ j ∈ negSide square, simplexForm (square ∘ j.succAbove) wallPoint) := by
  refine ⟨square_gp, square_not_generic, ?_⟩
  rw [square_wall_values.1, square_wall_values.2]
  norm_num

theorem control_signed_wrong : GeneralPosition square ∧ Generic square genericPoint ∧
    (∑ j ∈ posSide square, signedForm (square ∘ j.succAbove) genericPoint) ≠
      (∑ j ∈ negSide square, signedForm (square ∘ j.succAbove) genericPoint) := by
  refine ⟨square_gp, square_generic, ?_⟩
  rw [square_signed_values.1, square_signed_values.2]
  norm_num

def faceQ : Fin 2 → Fin 2 → ℚ := ![![0,0], ![1,0]]
def face : Fin 2 → Fin 2 → ℝ := fun i j => (faceQ i j : ℝ)
def apexAQ : Fin 2 → ℚ := ![0,1]
def apexBQ : Fin 2 → ℚ := ![1,1]
def apexA : Fin 2 → ℝ := fun j => (apexAQ j : ℝ)
def apexB : Fin 2 → ℝ := fun j => (apexBQ j : ℝ)

lemma face_dets : (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexA)).det = 1 ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexB)).det = 1 := by
  have ha : (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexA)).det =
      ((formsHomogQ (Fin.snoc (α := fun _ => Fin 2 → ℚ) faceQ apexAQ)).det : ℝ) := by
    change (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (fun i j => (faceQ i j : ℝ))
      (fun j => (apexAQ j : ℝ)))).det = _
    rw [forms_snoc_cast, forms_det_cast]
  have hb : (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexB)).det =
      ((formsHomogQ (Fin.snoc (α := fun _ => Fin 2 → ℚ) faceQ apexBQ)).det : ℝ) := by
    change (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) (fun i j => (faceQ i j : ℝ))
      (fun j => (apexBQ j : ℝ)))).det = _
    rw [forms_snoc_cast, forms_det_cast]
  have haQ : (formsHomogQ (Fin.snoc (α := fun _ => Fin 2 → ℚ) faceQ apexAQ)).det = 1 := by decide +kernel
  have hbQ : (formsHomogQ (Fin.snoc (α := fun _ => Fin 2 → ℚ) faceQ apexBQ)).det = 1 := by decide +kernel
  rw [ha, hb, haQ, hbQ]
  norm_num

theorem control_opposite_needed :
    (∑ i : Fin 2, (![1/2,1/2] : Fin 2 → ℝ) i) = 1 ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexA)).det = 1 ∧
    (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexB)).det = 1 ∧
    residueFn face apexA (∑ i : Fin 2, (![1/2,1/2] : Fin 2 → ℝ) i • face i) +
      residueFn face apexB (∑ i : Fin 2, (![1/2,1/2] : Fin 2 → ℝ) i • face i) = 8 := by
  have hm : (∑ i : Fin 2, (![1/2,1/2] : Fin 2 → ℝ) i) = 1 := by norm_num [Fin.sum_univ_succ]
  refine ⟨hm, face_dets.1, face_dets.2, ?_⟩
  rw [residueFn_on_face _ _ _ hm, residueFn_on_face _ _ _ hm, face_dets.1, face_dets.2]
  norm_num [Fin.prod_univ_succ]

lemma unnormalized_residue : residueFn face apexA (∑ i : Fin 2, (![1,2] : Fin 2 → ℝ) i • face i) = -1/2 := by
  have hx : (∑ i : Fin 2, (![1,2] : Fin 2 → ℝ) i • face i) =
      fun j => ((![2,0] : Fin 2 → ℚ) j : ℝ) := by
    ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, face, faceQ]
  rw [hx]
  have hc : residueFn face apexA (fun j => ((![2,0] : Fin 2 → ℚ) j : ℝ)) =
      (formsResidueQ faceQ apexAQ ![2,0] : ℝ) := forms_residue_cast _ _ _
  rw [hc]
  have hQ : formsResidueQ faceQ apexAQ ![2,0] = -1/2 := by decide +kernel
  rw [hQ]
  norm_num

theorem control_sum_one_needed :
    (∑ i : Fin 2, (![1,2] : Fin 2 → ℝ) i) ≠ 1 ∧
    residueFn face apexA (∑ i : Fin 2, (![1,2] : Fin 2 → ℝ) i • face i) = -1/2 ∧
    (SignType.sign (homog (Fin.snoc (α := fun _ => Fin 2 → ℝ) face apexA)).det : ℝ) /
      (∏ i : Fin 2, (![1,2] : Fin 2 → ℝ) i) = 1/2 := by
  refine ⟨by norm_num [Fin.sum_univ_succ], unnormalized_residue, ?_⟩
  rw [face_dets.1]
  norm_num [Fin.prod_univ_succ]

def segmentQ : Fin 2 → Fin 1 → ℚ := ![![0], ![1]]
def segment : Fin 2 → Fin 1 → ℝ := fun i j => (segmentQ i j : ℝ)
def exteriorQ : Fin 1 → ℚ := ![2]
def sampleQ : Fin 1 → ℚ := ![1/2]
def exterior : Fin 1 → ℝ := fun j => (exteriorQ j : ℝ)
def sample : Fin 1 → ℝ := fun j => (sampleQ j : ℝ)

lemma segment_denominators : (homog segment).det ≠ 0 ∧
    (∀ i, (homog (Function.update segment i sample)).det ≠ 0) ∧
    ∀ i l, l ≠ i → (homog (Function.update (Function.update segment i exterior) l sample)).det ≠ 0 := by
  have hd : (homog segment).det = ((formsHomogQ segmentQ).det : ℝ) := forms_det_cast _
  have h0 : (formsHomogQ segmentQ).det ≠ 0 := by decide +kernel
  refine ⟨hd ▸ Rat.cast_ne_zero.mpr h0, ?_, ?_⟩
  · intro i
    change (homog (Function.update (fun a b => (segmentQ a b : ℝ)) i (fun b => (sampleQ b : ℝ)))).det ≠ 0
    rw [forms_update_cast, forms_det_cast]
    apply Rat.cast_ne_zero.mpr
    exact (by decide +kernel : ∀ i, (formsHomogQ (Function.update segmentQ i sampleQ)).det ≠ 0) i
  · intro i l hli
    change (homog (Function.update (Function.update (fun a b => (segmentQ a b : ℝ)) i
      (fun b => (exteriorQ b : ℝ))) l (fun b => (sampleQ b : ℝ)))).det ≠ 0
    simp_rw [forms_update_cast, forms_det_cast]
    apply Rat.cast_ne_zero.mpr
    exact (by decide +kernel : ∀ i l, l ≠ i →
      (formsHomogQ (Function.update (Function.update segmentQ i exteriorQ) l sampleQ)).det ≠ 0) i l hli

lemma exterior_values : simplexForm segment sample = 4 ∧
    (∑ i, simplexForm (Function.update segment i exterior) sample) = 4/3 := by
  have hc : simplexForm segment sample = (formsSimplexQ segmentQ sampleQ : ℝ) := forms_simplex_cast _ _
  have hu (i) : simplexForm (Function.update segment i exterior) sample =
      (formsSimplexQ (Function.update segmentQ i exteriorQ) sampleQ : ℝ) := by
    change simplexForm (Function.update (fun a b => (segmentQ a b : ℝ)) i (fun b => (exteriorQ b : ℝ))) _ = _
    rw [forms_update_cast]
    exact forms_simplex_cast _ _
  rw [hc]
  simp_rw [hu]
  have h0 : formsSimplexQ segmentQ sampleQ = 4 := by decide +kernel
  have h1 : (∑ i, formsSimplexQ (Function.update segmentQ i exteriorQ) sampleQ) = 4/3 := by decide +kernel
  constructor
  · rw [h0]; norm_num
  · simpa using congrArg (fun q : ℚ => (q : ℝ)) h1

theorem control_interior_needed :
    (homog segment).det ≠ 0 ∧
    (∀ i, (homog (Function.update segment i sample)).det ≠ 0) ∧
    (∀ i l, l ≠ i → (homog (Function.update (Function.update segment i exterior) l sample)).det ≠ 0) ∧
    simplexForm segment sample ≠ ∑ i, simplexForm (Function.update segment i exterior) sample := by
  refine ⟨segment_denominators.1, segment_denominators.2.1, segment_denominators.2.2, ?_⟩
  rw [exterior_values.1, exterior_values.2]
  norm_num

def negativeTriangleQ : Fin 3 → Fin 2 → ℚ := ![![0,0], ![0,1], ![1,0]]
def negativeTriangle : Fin 3 → Fin 2 → ℝ := fun i j => (negativeTriangleQ i j : ℝ)
def centroidQ : Fin 2 → ℚ := ![1/3,1/3]
def centroid : Fin 2 → ℝ := fun j => (centroidQ j : ℝ)

lemma negativeTriangle_det : (homog negativeTriangle).det = -1 := by
  have h : (homog negativeTriangle).det = ((formsHomogQ negativeTriangleQ).det : ℝ) := forms_det_cast _
  have hQ : (formsHomogQ negativeTriangleQ).det = -1 := by decide +kernel
  rw [h, hQ]
  norm_num

lemma negativeTriangle_denoms (i : Fin 3) : (homog (Function.update negativeTriangle i centroid)).det = -1/3 := by
  change (homog (Function.update (fun a b => (negativeTriangleQ a b : ℝ)) i (fun b => (centroidQ b : ℝ)))).det = _
  rw [forms_update_cast, forms_det_cast]
  have hQ : ∀ i, (formsHomogQ (Function.update negativeTriangleQ i centroidQ)).det = -1/3 := by decide +kernel
  rw [hQ i]
  norm_num

theorem control_naive_power_wrong :
    (homog negativeTriangle).det = -1 ∧
    (∀ i, (homog (Function.update negativeTriangle i centroid)).det / (homog negativeTriangle).det = 1/3) ∧
    |(homog negativeTriangle).det| ^ 2 / (∏ i, (homog (Function.update negativeTriangle i centroid)).det) = -27 ∧
    simplexForm negativeTriangle centroid = 27 := by
  refine ⟨negativeTriangle_det, ?_, ?_, ?_⟩
  · intro i; rw [negativeTriangle_denoms, negativeTriangle_det]; norm_num
  · simp_rw [negativeTriangle_det, negativeTriangle_denoms]
    norm_num [Fin.prod_univ_succ]
  · unfold simplexForm
    simp_rw [negativeTriangle_det, negativeTriangle_denoms]
    norm_num [Fin.prod_univ_succ]
end Laminar.FormsControls
