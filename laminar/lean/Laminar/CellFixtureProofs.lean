/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.CellFrozen
import Laminar.CellFixtures
import Laminar.GeneralPositionFixtures
noncomputable section
namespace Laminar.CellFixtures
open Laminar Laminar.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def tetraPlusQ : Fin 5 → Fin 3 → ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/5, 1/5, 1/5]]

lemma tetraPlusQ_minors : ∀ a b c d : Fin 5,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    rationalOrient tetraPlusQ ![a,b,c,d] ≠ 0 := by decide +kernel

theorem tetraPlus_gp : GeneralPosition tetraPlus := by
  have h : GeneralPosition (fun i j => (tetraPlusQ i j : ℝ)) := by
    apply (generalPosition_iff_orient_ne_zero (by norm_num) _).mpr
    intro s hs
    rw [orient_cast]
    apply Rat.cast_ne_zero.mpr
    have he : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
    rw [he]
    exact tetraPlusQ_minors _ _ _ _ (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
      (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tetraPlus, tetraPlusQ]

lemma tetraPlus_circuit : cellCircuit tetraPlus = ![-2/5, -1/5, -1/5, -1/5, 1] := by
  ext i
  fin_cases i <;> norm_num [cellCircuit, circuitCoeff, orient_three, tetraPlus, Fin.succAbove,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Fin.reduceFinMk, Fin.lt_def, Fin.ext_iff]

theorem tetraPlus_sides : posSide tetraPlus = {4} ∧ negSide tetraPlus = {0, 1, 2, 3} := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [Fin.ext_iff, posSide, negSide, tetraPlus_circuit, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

theorem tetraPlus_splits : (splitPairs tetraPlus).card = 6 := by
  rw [splitPairs_card tetraPlus tetraPlus_gp, tetraPlus_sides.1, tetraPlus_sides.2]
  decide

theorem tetraPlus_supporting : ∀ Fs ∈ threeFacets, Supporting tetraPlus Fs := by
  intro Fs hFs
  simp only [threeFacets, Finset.mem_insert, Finset.mem_singleton] at hFs
  rcases hFs with rfl | rfl | rfl <;> constructor
  all_goals first | exact (by decide) | skip
  all_goals intro i j hij hi hj
  all_goals rw [supporting_iff tetraPlus tetraPlus_gp hij]
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, tetraPlus_circuit, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail] at *
lemma tetraPlus_two_supporting : ∀ Fs ∈ twoFacets, Supporting tetraPlus Fs := by
  intro Fs hFs
  apply tetraPlus_supporting Fs
  simp only [twoFacets, Finset.mem_insert, Finset.mem_singleton] at hFs
  simp only [threeFacets, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem tetraPlus_frozen : Frozen tetraPlus threeFacets := by
  rw [frozen_iff tetraPlus tetraPlus_gp threeFacets tetraPlus_supporting,
    tetraPlus_sides.1, tetraPlus_sides.2]
  decide

theorem tetraPlus_not_frozen : ¬ Frozen tetraPlus twoFacets := by
  rw [frozen_iff tetraPlus tetraPlus_gp twoFacets tetraPlus_two_supporting,
    tetraPlus_sides.1, tetraPlus_sides.2]
  decide
end Laminar.CellFixtures
