/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ControlDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace OG.Control
open Matrix

theorem all_resolutions_count : allResolutionCount 3 = 30 := by decide +kernel

theorem duplicate_identity_fails :
    (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) * eta 1 (R := ℚ) *
      (duplicateLift (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)))ᵀ) ⟨0,by decide⟩ ⟨0,by decide⟩ = 0 := by
  decide +kernel

theorem disconnected_plant : plantGamma = false := by decide +kernel

private theorem star_chart : chart star starValues =
    !![0,1,-1/6,1/10; -1,0,1/6,-1/10; 1/6,-1/6,0,1/15; -1/10,1/10,-1/15,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem star_literal : literalChart star starValues =
    !![0,0,-1/6,1/10; 0,0,1/6,-1/10; 1/6,-1/6,0,1/15; -1/10,1/10,-1/15,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem star_minor (M : Matrix (Fin 4) (Col 4) ℚ) :
    plucker M starIndex = (M.submatrix id (fun i => (colEquiv 4).symm (![1,3,4,5] i))).det := by
  have hc : starIndex.card = 4 := by decide +kernel
  have hs : starIndex.sort (· ≤ ·) = [1,3,4,5] := by
    unfold starIndex
    rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),
      Finset.sort_insert (· ≤ ·) (by decide) (by decide),
      Finset.sort_insert (· ≤ ·) (by decide) (by decide),Finset.sort_singleton]
    rfl
  have hi : ∀ i : Fin 4, (starIndex.orderIsoOfFin hc i).val = (![1,3,4,5] i : Fin 8) := by
    intro i
    fin_cases i <;> simp only [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,hs] <;> rfl
  unfold plucker
  rw [dif_pos hc]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, id_eq]
  erw [hi j]

theorem glued_chart_fails :
    plucker (lift (chart star starValues)) starIndex = 1/5 ∧
    plucker (lift (literalChart star starValues)) starIndex = 1/15 := by
  rw [star_minor,star_minor,star_chart,star_literal]
  norm_num [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.det_unique,
    lift,colEquiv,finProdFinEquiv,Fin.divNat,Fin.modNat]
  all_goals decide +kernel

private theorem two_left (M : Matrix (Fin 2) (Col 2) ℚ) :
    plucker M (cycInterval 2 0 2) = (M.submatrix id (fun i => (colEquiv 2).symm (![0,1] i))).det := by
  let I : Finset (Fin 4) := {⟨0,by decide⟩,⟨1,by decide⟩}
  have hI : cycInterval 2 0 2 = I := by decide +kernel
  have hc : I.card = 2 := by decide +kernel
  have hs : I.sort (· ≤ ·) = [0,1] := by
    dsimp [I]
    rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),Finset.sort_singleton]
  have hi : ∀ i : Fin 2, (I.orderIsoOfFin hc i).val = (![0,1] i : Fin 4) := by
    intro i
    fin_cases i <;> simp only [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,hs] <;> rfl
  unfold plucker
  rw [hI,dif_pos hc]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,id_eq]
  erw [hi j]

private theorem two_right (M : Matrix (Fin 2) (Col 2) ℚ) :
    plucker M ((cycInterval 2 0 2)ᶜ) = (M.submatrix id (fun i => (colEquiv 2).symm (![2,3] i))).det := by
  let I : Finset (Fin 4) := {⟨2,by decide⟩,⟨3,by decide⟩}
  have hI : (cycInterval 2 0 2)ᶜ = I := by decide +kernel
  have hc : I.card = 2 := by decide +kernel
  have hs : I.sort (· ≤ ·) = [2,3] := by
    dsimp [I]
    rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide),Finset.sort_singleton]
  have hi : ∀ i : Fin 2, (I.orderIsoOfFin hc i).val = (![2,3] i : Fin 4) := by
    intro i
    fin_cases i <;> simp only [Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,hs] <;> rfl
  unfold plucker
  rw [hI,dif_pos hc]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,id_eq]
  erw [hi j]

theorem minus_complement_fails :
    plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2) = 2 ∧
    plucker (lift (skewTwo (1 : ℚ))) (cycInterval 2 0 2)ᶜ = 2 := by
  rw [two_left,two_right]
  norm_num [Matrix.det_fin_two,lift,skewTwo,colEquiv,finProdFinEquiv,Fin.divNat,Fin.modNat]
end OG.Control
#print axioms OG.Control.glued_chart_fails
#print axioms OG.Control.minus_complement_fails
