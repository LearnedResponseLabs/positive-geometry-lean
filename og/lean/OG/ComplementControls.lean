/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementAssembly
set_option backward.isDefEq.respectTransparency false
namespace OG.L1

theorem singleton_minor {R : Type*} [CommRing R] {m : ℕ}
    (X : Matrix (Fin 1) (Fin m) R) (a : Fin m) : TP.maxMinor X {a} = X 0 a := by
  have hc : ({a} : Finset (Fin m)).card = 1 := by simp
  have hi : TP.index ⟨{a},hc⟩ = fun _ => a := by
    symm
    apply Finset.orderEmbOfFin_unique hc
    · intro i; simp
    · intro i j hij; fin_cases i; fin_cases j; omega
  simp [TP.maxMinor_eq_old_body,hc,hi,Matrix.det_fin_one]

end OG.L1
namespace OG
open L1
/-- Removing skewness gives complementary minors 3 and -1 in rank one. -/
theorem complement_skew_control :
    let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
    plucker (lift A) {0} = 3 ∧ plucker (lift A) {1} = -1 := by
  dsimp only
  rw [plucker_eq_maxMinor,plucker_eq_maxMinor,singleton_minor,singleton_minor]
  norm_num [lift,Matrix.submatrix_apply,colEquiv,finProdFinEquiv,Fin.divNat,Fin.modNat]
end OG
#print axioms OG.complement_skew_control
