/- SPDX-License-Identifier: Apache-2.0 -/
import OG.ComplementBlocks
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators
namespace OG.L1
variable {R : Type*} [CommRing R]

def dualLift (N : ℕ) : Matrix (Fin N) (Col N) R := lift (0 : Matrix (Fin N) (Fin N) R) * eta N
def dualLinear (N : ℕ) : Matrix (Fin N) (Fin (2*N)) R := (dualLift N).submatrix id (colEquiv N).symm
def coLinear {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin (2*N)) (Fin N) R :=
  (eta N * (lift A)ᵀ).submatrix (colEquiv N).symm id

theorem lift_zero_apply {N : ℕ} (r : Fin N) (c : Col N) :
    lift (0 : Matrix (Fin N) (Fin N) R) r c = if r = c.1 then 1 else 0 := by simp [lift]

theorem eta_sq (N : ℕ) : eta N * eta N = (1 : Matrix (Col N) (Col N) R) := by
  rw [eta,Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply,Matrix.one_apply]
  split_ifs <;> simp_all [eq_comm]

theorem lift_shear {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : lift A = lift 0 + A * dualLift N := by
  have hd (r : Fin N) (c : Col N) : dualLift N r c =
      (if r = c.1 then (1 : R) else 0) * (if c.2.val = 0 then 1 else -1) := by
    simp only [dualLift,eta,Matrix.mul_diagonal,lift_zero_apply]
  ext r c
  simp only [Matrix.add_apply,Matrix.mul_apply,hd,lift_zero_apply]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [lift]
  split_ifs <;> simp <;> ring

theorem linearLift_shear {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    linearLift A = linearLift 0 + A * dualLinear N := by
  unfold linearLift dualLinear
  rw [lift_shear,Matrix.submatrix_add]
  simp only [Pi.add_apply]
  rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
  simp only [Matrix.submatrix_id_id]

theorem base_mul_lift_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    lift (0 : Matrix (Fin N) (Fin N) R) * (lift A)ᵀ = (2 : R) • (1 : Matrix (Fin N) (Fin N) R) := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.transpose_apply,lift_zero_apply,lift,
    Matrix.zero_apply,add_zero,sub_zero,Fin.val_zero,Fin.val_one,if_true,show (1 : ℕ) = 0 ↔ False from by decide,if_false]
  have hterm (j : Fin N) :
      (if r = j then (1 : R) else 0) * ((if s = j then 1 else 0)+A s j) +
      (if r = j then (1 : R) else 0) * ((if s = j then 1 else 0)-A s j) =
      if r = j then 2*(if s = j then 1 else 0) else 0 := by split_ifs <;> ring
  simp only [hterm,Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hrs : r = s
  · subst s; simp
  · simp [hrs,Ne.symm hrs]

theorem linear_coLinear_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (hA : Aᵀ = -A) :
    linearLift A * coLinear A = 0 := by
  unfold linearLift coLinear
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,← Matrix.mul_assoc,lift_isotropic A hA]

theorem dual_coLinear {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    dualLinear N * coLinear A = (2 : R) • (1 : Matrix (Fin N) (Fin N) R) := by
  unfold dualLinear coLinear dualLift
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,Matrix.mul_assoc,
    ← Matrix.mul_assoc (eta N),eta_sq,Matrix.one_mul,base_mul_lift_transpose]

end OG.L1
