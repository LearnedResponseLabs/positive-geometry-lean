/- SPDX-License-Identifier: Apache-2.0 -/
import PG.LinearAlgebra.Pfaffian.Form
import Mathlib.LinearAlgebra.Matrix.BilinearForm
noncomputable section
open scoped BigOperators
namespace PG.LinearAlgebra
variable {R : Type*} [CommRing R]

lemma pf_pairing_matrix {M : Type*} {m : ℕ} (b : M → M → R) (v : Fin (2*m) → M) :
    pf (fun i j => b (v i) (v j)) = pairingRec b v := by
  erw [pf_eq_pairingRec, pairingRec_comp]
  rfl

lemma toBilin_congr {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (X : Matrix (Fin k) (Fin n) R) :
    (fun i j => A.toBilin' (X i) (X j)) = X * A * X.transpose := by
  ext i j
  simp only [Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  exact Finset.sum_comm

lemma pf_exists_form {n m : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) :
    ∃ F : (Fin n → R) [⋀^Fin (2*m)]→ₗ[R] R,
      ∀ X : Matrix (Fin (2*m)) (Fin n) R, F X = pf (X * A * X.transpose) := by
  obtain ⟨F, hF⟩ := pairingRec_exists_form A.toBilin'
    (fun x => by rw [Matrix.toBilin'_apply]; exact alt_quadratic hA x) m
  refine ⟨F, fun X => ?_⟩
  erw [hF, ← pf_pairing_matrix, toBilin_congr]

lemma pf_form_basis {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (F : (Fin n → R) [⋀^Fin (2*m)]→ₗ[R] R)
    (hF : ∀ X : Matrix (Fin (2*m)) (Fin n) R, F X = pf (X*A*X.transpose))
    (f : Fin (2*m) → Fin n) :
    F (fun i => Pi.single (f i) 1) = pf (A.submatrix f f) := by
  erw [hF, ← toBilin_congr]
  congr 1
  ext i j
  exact Matrix.toBilin'_single A (f i) (f j)

theorem pf_submatrix_perm {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) (σ : Equiv.Perm (Fin (2*m))) :
    pf (A.submatrix σ σ) = (Equiv.Perm.sign σ : R) * pf A := by
  obtain ⟨F, hF⟩ := pf_exists_form (m := m) A hA
  have h := F.map_perm (fun i => Pi.single i 1) σ
  erw [pf_form_basis A F hF σ, pf_form_basis A F hF id] at h
  simpa [Units.smul_def, zsmul_eq_mul] using h

theorem pf_congr {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) R)
    (hA : IsAlt A) (B : Matrix (Fin (2*m)) (Fin (2*m)) R) :
    pf (B * A * B.transpose) = B.det * pf A := by
  obtain ⟨F, hF⟩ := pf_exists_form (m := m) A hA
  have h := congrArg (fun G : (Fin (2*m) → R) [⋀^Fin (2*m)]→ₗ[R] R => G B)
    (F.eq_smul_basis_det (Pi.basisFun R (Fin (2*m))))
  erw [hF] at h
  have hb : (Pi.basisFun R (Fin (2*m))).det B = B.det := by
    erw [Module.Basis.det_apply]
    change B.transpose.det = B.det
    exact Matrix.det_transpose B
  have he : F (Pi.basisFun R (Fin (2*m))) = pf A := by
    have eb : (Pi.basisFun R (Fin (2*m)) : _ → _) = (fun i => Pi.single i 1) := by
      funext i
      simp [Pi.basisFun_apply]
    rw [eb]
    simpa using pf_form_basis A F hF id
  change pf (B * A * B.transpose) = F (Pi.basisFun R (Fin (2*m))) *
    (Pi.basisFun R (Fin (2*m))).det B at h
  rw [he, hb] at h
  exact h.trans (mul_comm _ _)
end PG.LinearAlgebra
