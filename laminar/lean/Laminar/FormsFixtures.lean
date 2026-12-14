/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FormsRational
import Laminar.GeneralPositionFixtures
noncomputable section
open scoped Matrix
open Finset
namespace Laminar.FormsFixtures
open Laminar
set_option maxRecDepth 65536
set_option maxHeartbeats 0
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

def hexLiftQ : Fin 6 → Fin 3 → ℚ :=
  ![![1, 0, 1], ![1/2, 1, 3], ![-1/2, 1, 1], ![-1, 0, 4], ![-1/2, -1, 1], ![1/2, -1, 5]]

lemma hexLiftQ_minors : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Fixtures.rationalOrient hexLiftQ ![a,b,c,d] ≠ 0 := by decide +kernel

theorem hexLift_gp : GeneralPosition hexLift := by
  convert Fixtures.gp_of_rational hexLiftQ hexLiftQ_minors using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hexLiftQ, hexLift]

theorem pocketPoint_inside :
    ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • hexLift (![0, 1, 2, 5] i) = pocketPoint := by
  refine ⟨![4/11, 1/11, 3/11, 3/11], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, hexLift, pocketPoint]

lemma tile0125 : tileForm hexLift {0, 1, 2, 5} pocketPoint =
    simplexForm (hexLift ∘ ![0, 1, 2, 5]) pocketPoint := by
  apply forms_tile_ordered
  · decide
  · decide
  · decide

lemma tile0245 : tileForm hexLift {0, 2, 4, 5} pocketPoint =
    simplexForm (hexLift ∘ ![0, 2, 4, 5]) pocketPoint := by
  apply forms_tile_ordered
  · decide
  · decide
  · decide

lemma tile2345 : tileForm hexLift {2, 3, 4, 5} pocketPoint =
    simplexForm (hexLift ∘ ![2, 3, 4, 5]) pocketPoint := by
  apply forms_tile_ordered
  · decide
  · decide
  · decide

theorem pocket_tile_values :
    tileForm hexLift {0, 1, 2, 5} pocketPoint = 14641 / 288 ∧
      tileForm hexLift {0, 2, 4, 5} pocketPoint = -131769 / 4186 ∧
      tileForm hexLift {2, 3, 4, 5} pocketPoint = -1830125 / 82732 := by
  rw [tile0125, tile0245, tile2345]
  let q : Fin 3 → ℚ := ![9/22, 1/11, 25/11]
  have hX : hexLift = fun i j => (hexLiftQ i j : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [hexLift, hexLiftQ]
  have hq : pocketPoint = fun j => (q j : ℝ) := by
    ext j; fin_cases j <;> norm_num [pocketPoint, q]
  rw [hX, hq]
  change simplexForm (fun i j => ((hexLiftQ ∘ ![0,1,2,5]) i j : ℝ)) _ = _ ∧
    simplexForm (fun i j => ((hexLiftQ ∘ ![0,2,4,5]) i j : ℝ)) _ = _ ∧
    simplexForm (fun i j => ((hexLiftQ ∘ ![2,3,4,5]) i j : ℝ)) _ = _
  simp_rw [forms_simplex_cast]
  have h0 : formsSimplexQ (hexLiftQ ∘ ![0,1,2,5]) q = 14641 / 288 := by decide +kernel
  have h1 : formsSimplexQ (hexLiftQ ∘ ![0,2,4,5]) q = -131769 / 4186 := by decide +kernel
  have h2 : formsSimplexQ (hexLiftQ ∘ ![2,3,4,5]) q = -1830125 / 82732 := by decide +kernel
  rw [h0, h1, h2]
  norm_num


theorem pocket_union_negative :
    unionForm hexLift pocketTiles pocketPoint = -203817361 / 73771488 ∧
      unionForm hexLift pocketTiles pocketPoint < 0 := by
  have h : unionForm hexLift pocketTiles pocketPoint = -203817361 / 73771488 := by
    have h01 : ({0, 1, 2, 5} : Finset (Fin 6)) ≠ {0, 2, 4, 5} := by decide
    have h02 : ({0, 1, 2, 5} : Finset (Fin 6)) ≠ {2, 3, 4, 5} := by decide
    have h12 : ({0, 2, 4, 5} : Finset (Fin 6)) ≠ {2, 3, 4, 5} := by decide
    norm_num [unionForm, pocketTiles, h01, h02, h12, pocket_tile_values.1, pocket_tile_values.2.1, pocket_tile_values.2.2]
  rw [h]
  norm_num
end Laminar.FormsFixtures
