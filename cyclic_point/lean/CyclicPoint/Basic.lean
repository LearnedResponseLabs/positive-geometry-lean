/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Defs
import PG.LinearAlgebra.Finite
import Mathlib.Tactic.Linarith
set_option Elab.async false
noncomputable section
open scoped BigOperators
namespace CyclicPoint
variable {n k : ℕ}

theorem part_restrict (X : Matrix (Fin k) (Fin n) ℝ)
    (F : Finset (Finset (Fin n))) (hsub : F ⊆ bases n k)
    (hzero : ∀ I ∈ bases n k, I ∉ F → TP.maxMinor X I = 0) :
    part X = PG.participation F (TP.maxMinor X) := by
  unfold part PG.participation PG.total PG.squares
  rw [Finset.sum_subset hsub (fun I hI hn => hzero I hI hn),
    Finset.sum_subset hsub (fun I hI hn => by rw [hzero I hI hn]; simp)]

theorem cleanRepresentative (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (hsub : F ⊆ bases n k) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ I ∈ F, TP.maxMinor X I = c)
    (hzero : ∀ I ∈ bases n k, I ∉ F → TP.maxMinor X I = 0) :
    part X = F.card := by
  rw [part_restrict X F hsub hzero]
  exact PG.uniformPart F _ hF c hc.ne' hpos

theorem cleanRepresentativeBound (X : Matrix (Fin k) (Fin n) ℝ)
    (hX : FullRowRank X) (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (hsub : F ⊆ bases n k) (hp : ∀ I ∈ F, 0 < TP.maxMinor X I)
    (hzero : ∀ I ∈ bases n k, I ∉ F → TP.maxMinor X I = 0) :
    part X ≤ F.card ∧ (part X = F.card ↔ PG.ConstantOn F (TP.maxMinor X)) := by
  rw [part_restrict X F hsub hzero]
  have hb := PG.cleanBound F (TP.maxMinor X) hF hp
  unfold PG.participation
  exact ⟨(div_le_iff₀ hb.1).mpr hb.2.1, (div_eq_iff hb.1.ne').trans hb.2.2⟩

theorem rowChangeMinor (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (I : Bases n k) :
    plucker (R * X) I = R.det * plucker X I := by
  unfold plucker
  have he : (R * X).submatrix id (TP.index I) = R * X.submatrix id (TP.index I) := by
    ext a b; simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [he, Matrix.det_mul]

theorem maxMinor_rowChange (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (I : Finset (Fin n)) :
    TP.maxMinor (R * X) I = R.det * TP.maxMinor X I := by
  by_cases hI : I.card = k
  · simpa [plucker, TP.maxMinor, hI] using rowChangeMinor X R ⟨I,hI⟩
  · simp [TP.maxMinor,hI]

theorem rowChangePart (X : Matrix (Fin k) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) (hR : R.det ≠ 0) : part (R * X) = part X := by
  unfold part
  have he : TP.maxMinor (R * X) = fun I => R.det * TP.maxMinor X I := funext (maxMinor_rowChange X R)
  rw [he]
  exact PG.scalePart _ _ _ hR
end CyclicPoint
