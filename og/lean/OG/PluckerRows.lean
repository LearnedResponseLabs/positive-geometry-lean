/- SPDX-License-Identifier: Apache-2.0
   Division-free Cramer/Laplace proof. No exterior algebra or domain assumption. -/
import OG.Layer1Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.L1

private theorem row_swap_det {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i j : Fin k) (hij : i ≠ j)
    (a b : Fin k → R) :
    ((M.updateRow i b).updateRow j a).det = -((M.updateRow i a).updateRow j b).det := by
  have h := (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).map_swap
    ((M.updateRow i a).updateRow j b) hij
  have he : ((M.updateRow i a).updateRow j b) ∘ Equiv.swap i j =
      (M.updateRow i b).updateRow j a := by
    funext x y
    simp [Function.comp_def,Equiv.swap_apply_def,Matrix.updateRow_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [he] at h
  exact h

theorem row_plucker {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i j : Fin k) (hij : i ≠ j)
    (a b c d : Fin k → R) :
    ((M.updateRow i a).updateRow j b).det * ((M.updateRow i c).updateRow j d).det =
    ((M.updateRow i a).updateRow j c).det * ((M.updateRow i b).updateRow j d).det -
    ((M.updateRow i a).updateRow j d).det * ((M.updateRow i b).updateRow j c).det := by
  let A := (M.updateRow i a).updateRow j b
  let C := M.updateRow i c
  let v := Matrix.cramer Aᵀ d
  have hsum : (∑ l, v l • A l) = A.det • d := by
    have hh := Matrix.mulVec_cramer Aᵀ d
    ext x
    have h := congrFun hh x
    simpa [v,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm] using h
  have hexp : A.det * (C.updateRow j d).det =
      ∑ l, v l * (C.updateRow j (A l)).det := by
    rw [← Matrix.det_updateRow_smul, ← hsum]
    change (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R)
      (Function.update C j (∑ l, v l • A l)) = _
    rw [AlternatingMap.map_update_sum]
    simp only [AlternatingMap.map_update_smul,smul_eq_mul]
    rfl
  let f := fun l => v l * (C.updateRow j (A l)).det
  have hz (l) (hli : l ≠ i) (hlj : l ≠ j) : f l = 0 := by
    have hAC : A l = C l := by simp [A,C,hli,hlj]
    dsimp [f]
    rw [hAC,Matrix.det_updateRow_eq_zero hlj,mul_zero]
  have htwo : (∑ l, f l) = f i + f j := by
    have hsubset : ({i,j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsubset (by
      intro l _ hl
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
      exact hz l hl.1 hl.2)]
    simp [hij]
  change A.det * (C.updateRow j d).det = _ at hexp
  change A.det * (C.updateRow j d).det = _
  rw [hexp,show (∑ l, v l * (C.updateRow j (A l)).det) = f i + f j from htwo]
  have hvi : v i = ((M.updateRow i d).updateRow j b).det := by
    dsimp [v]
    rw [Matrix.cramer_transpose_apply]
    congr 1
    simp [A,Matrix.updateRow_comm _ hij,Matrix.updateRow_idem]
  have hvj : v j = ((M.updateRow i a).updateRow j d).det := by
    dsimp [v]
    rw [Matrix.cramer_transpose_apply]
    simp [A,Matrix.updateRow_idem]
  dsimp [f]
  rw [hvi,hvj]
  simp only [A,C,Matrix.updateRow_self,Matrix.updateRow_ne hij]
  rw [row_swap_det M i j hij b d,row_swap_det M i j hij a c,row_swap_det M i j hij b c]
  ring
end OG.L1

namespace OG
theorem plucker_three_term_rows {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i j : Fin k) (hij : i ≠ j)
    (a b c d : Fin k → R) :
    ((M.updateRow i a).updateRow j b).det * ((M.updateRow i c).updateRow j d).det -
    ((M.updateRow i a).updateRow j c).det * ((M.updateRow i b).updateRow j d).det +
    ((M.updateRow i a).updateRow j d).det * ((M.updateRow i b).updateRow j c).det = 0 := by
  rw [L1.row_plucker M i j hij a b c d]
  ring
end OG
#print axioms OG.plucker_three_term_rows
