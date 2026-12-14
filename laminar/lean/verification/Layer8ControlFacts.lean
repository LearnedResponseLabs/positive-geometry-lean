/- SPDX-License-Identifier: Apache-2.0 -/
import Laminar.FlipPositive
import Laminar.GeneralPositionFixtures

noncomputable section
open scoped Matrix
namespace Laminar.Layer8Controls
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.vecHead Matrix.vecTail

theorem K7 :
    let X : Config 4 2 := ![![0,0],![3,1],![2,5],![-1,4]]
    let z : Fin 2 → ℝ := ![1,-2]
    delta X z 0 2 * delta X z 1 3 = -162 ∧
      delta X z 0 1 * delta X z 2 3 - delta X z 0 3 * delta X z 1 2 = -118 ∧
      delta X z 0 2 * delta X z 1 3 ≠
        delta X z 0 1 * delta X z 2 3 - delta X z 0 3 * delta X z 1 2 := by
  norm_num [delta]

theorem K8a :
    let X : Config 4 2 := ![![0,0],![4,0],![5,3],![2,5]]
    let z : Fin 2 → ℝ := ![-3,-1]
    (∀ a b c : Fin 4, a < b → b < c → 0 < orient X ![a,b,c]) ∧
      (∀ c : Fin 4, c ≠ 0 → c ≠ 3 →
        side2 (X 0) (X 3) z * side2 (X 0) (X 3) (X c) < 0) ∧ delta X z 0 1 = -4 := by
  dsimp only
  refine ⟨?_,?_,by norm_num [delta]⟩
  · intro a b c
    rw [← flip_side_orient]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [side2,Fin.lt_def,Fin.ext_iff]
  · intro c
    fin_cases c <;> norm_num [side2,Fin.ext_iff]

theorem K10 :
    let X : Config 5 3 := ![![0,0,0],![8,0,0],![0,8,0],![0,0,8],![1,1,1]]
    (posSide X).card = 1 ∧ (negSide X).card = 4 := by
  dsimp only
  let X : Config 5 3 := ![![0,0,0],![8,0,0],![0,8,0],![0,0,8],![1,1,1]]
  change (posSide X).card = 1 ∧ (negSide X).card = 4
  have hc : cellCircuit X = ![-320,-64,-64,-64,512] := by
    ext i
    fin_cases i <;> norm_num [cellCircuit,circuitCoeff,Fixtures.orient_three,X,Fin.succAbove,
      Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,Fin.reduceFinMk,Fin.lt_def,Fin.ext_iff]
  have hp : posSide X = {4} := by
    ext i; fin_cases i <;> norm_num [posSide,hc,Fin.ext_iff]
  have hn : negSide X = {0,1,2,3} := by
    ext i; fin_cases i <;> norm_num [negSide,hc,Fin.ext_iff]
  rw [hp,hn]
  decide

theorem K11 :
    let X : Config 5 3 := ![![0,0,0],![1,2,0],![3,-1,1],![0,1,4],![2,2,2]]
    let z : Fin 3 → ℝ := ![1,0,-1]
    delta3 X z 0 3 4 * delta3 X z 0 1 2 = -36 ∧
      delta3 X z 0 1 3 * delta3 X z 0 2 4 + delta3 X z 0 1 4 * delta3 X z 0 2 3 = -132 ∧
      delta3 X z 0 3 4 * delta3 X z 0 1 2 ≠
        delta3 X z 0 1 3 * delta3 X z 0 2 4 + delta3 X z 0 1 4 * delta3 X z 0 2 3 := by
  norm_num [delta3,Matrix.det_fin_three]

theorem K12 :
    let t : Fin 5 → ℝ := ![0,1,2,3,4]
    let S : Finset (Fin 5) := {0,1,2,3}
    (∃ (a : Fin 3 → ℝ) (b : ℝ),
      (∀ s ∈ S, a ⬝ᵥ momentCurve t s + b = t s ^ 4) ∧
      ∀ j ∉ S, a ⬝ᵥ momentCurve t j + b < t j ^ 4) ∧ S ∉ positiveTiles 1 := by
  dsimp only
  refine ⟨⟨![6,-11,6],0,?_,?_⟩,by decide⟩
  · intro s
    fin_cases s <;> norm_num [momentCurve,dotProduct,Fin.sum_univ_succ,Fin.ext_iff]
  · intro j
    fin_cases j <;> norm_num [momentCurve,dotProduct,Fin.sum_univ_succ,Fin.ext_iff]

theorem K13 :
    let t : Fin 5 → ℝ := ![0,2,1,3,4]
    let S : Finset (Fin 5) := {0,1,3,4}
    S ∈ upperLiftCells (momentCurve t) (fun i => t i ^ 4) ∧ S ∉ positiveTiles 1 := by
  dsimp only
  refine ⟨?_,by decide⟩
  simp only [upperLiftCells,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨by decide,![24,-26,9],0,?_,?_⟩
  · intro s
    fin_cases s <;> norm_num [momentCurve,dotProduct,Fin.sum_univ_succ,Fin.ext_iff]
  · intro j
    fin_cases j <;> norm_num [momentCurve,dotProduct,Fin.sum_univ_succ,Fin.ext_iff]

end Laminar.Layer8Controls
