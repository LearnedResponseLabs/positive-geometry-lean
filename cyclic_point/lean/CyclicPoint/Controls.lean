/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Endpoint
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace CyclicPoint
variable {n k : ℕ}

theorem rankOnePart (w : Fin n → ℝ) :
    part (fun (_ : Fin 1) j => w j) = PG.participation Finset.univ w := by
  have hm : ∀ j : Fin n, TP.maxMinor (fun (_ : Fin 1) j => w j) {j} = w j := by
    intro j
    have hi : TP.index (⟨{j},Finset.card_singleton j⟩ : Bases n 1) 0 = j := by
      exact Finset.mem_singleton.mp (({j} : Finset (Fin n)).orderIsoOfFin (Finset.card_singleton j) 0).property
    simp only [TP.maxMinor, dif_pos (Finset.card_singleton j), Matrix.det_fin_one]
    change w (TP.index (⟨{j},Finset.card_singleton j⟩ : Bases n 1) 0) = w j
    rw [hi]
  simp only [part, PG.participation, PG.total, PG.squares, bases, Finset.powersetCard_one,
    Finset.sum_map, Function.Embedding.coeFn_mk, hm]

theorem endpoint21 :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1,1,0; 0,0,1]
    part X = 2 ∧
    (X.submatrix id ![0,1]).det = 0 ∧ (X.submatrix id ![0,2]).det = 1 ∧
    (X.submatrix id ![1,2]).det = 1 ∧
    (∀ J : Finset (Fin 2), J.card = 2 → (0 : Fin 2) ∈ J) := by
  dsimp only
  let D : OrderedBlocks 3 2 := ⟨![0,0,1], by decide, by decide⟩
  have he : endpointMatrix D = (!![1,1,0; 0,0,1] : Matrix (Fin 2) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [endpointMatrix, D, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have h0 : blockSize D 0 = 2 := by decide
  have h1 : blockSize D 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← he, endpoint_part]
    norm_num [Fin.prod_univ_two, h0, h1]
  · norm_num [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro J hJ
    have he : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
    rw [he]; exact Finset.mem_univ _

theorem signTwo : (signMatrix 2).det = 1 := by
  norm_num [signMatrix, Matrix.det_fin_two]

theorem signedWrap :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1,1,0; 0,1,1]
    ((twistedShift X).submatrix id ![1,2]).det = 1 ∧
    ((Matrix.of fun i j => X i (finRotate 3 j)).submatrix id ![1,2]).det = -1 := by
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  have ha1 : (1 : Fin 3) + 1 = 2 := by decide
  have ha2 : (2 : Fin 3) + 1 = 0 := by decide
  norm_num [twistedShift, Matrix.det_fin_two, Matrix.submatrix_apply, hr1, hr2, ha1, ha2,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem controls :
    (1 * 1 - 1 * 1 + 1 * 1 : ℝ) ≠ 0 ∧
    ¬ (0 < (0 : ℝ)) ∧
    ((1 + 3 : ℝ)^2 * 0 + 1) / ((1^2 + 3^2 : ℝ) * 0 + 1) =
      ((2 + 2 : ℝ)^2 * 0 + 1) / ((2^2 + 2^2 : ℝ) * 0 + 1) ∧
    PG.participation (Finset.univ : Finset (Fin 2)) ![1,1] ≠
      PG.participation Finset.univ ![1,2] ∧
    PG.participation (Finset.univ : Finset (Fin 2)) ![1,-1] ≠
      PG.participation Finset.univ ![1,1] := by
  norm_num [PG.participation, PG.total, PG.squares, Fin.sum_univ_two]
end CyclicPoint
