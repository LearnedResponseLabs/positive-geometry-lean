/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer8.Hermitian
noncomputable section
open scoped BigOperators Matrix
namespace CyclicPoint.Layer8

lemma cNorm_projection_residual {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ)
    (hB : Bᴴ * B = 1) (x : Fin n → ℂ) :
    cNorm (x - B.mulVec (Bᴴ.mulVec x)) = cNorm x - cNorm (Bᴴ.mulVec x) := by
  let y := Bᴴ.mulVec x
  have h1 : dotProduct (star (B.mulVec y)) x = dotProduct (star y) y :=
    cInner_mulVec B y x
  have h2 : dotProduct (star x) (B.mulVec y) = dotProduct (star y) y := by
    have hs : star y = star x ᵥ* B := by
      simpa [y] using Matrix.star_mulVec Bᴴ x
    rw [Matrix.dotProduct_mulVec, ← hs]
  have h3 : dotProduct (star (B.mulVec y)) (B.mulVec y) = dotProduct (star y) y := by
    rw [cInner_mulVec, Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  change cNorm (x - B.mulVec y) = cNorm x - cNorm y
  simp only [cNorm_eq_re_dot, star_sub, sub_dotProduct, dotProduct_sub, h1, h2, h3,
    Complex.sub_re]
  ring

lemma row_mass_le_one {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ)
    (hB : Bᴴ * B = 1) (i : Fin n) : ∑ a, Complex.normSq (B i a) ≤ 1 := by
  have h := cNorm_nonneg (Pi.single i 1 - B.mulVec (Bᴴ.mulVec (Pi.single i 1)))
  rw [cNorm_projection_residual B hB] at h
  simpa [cNorm, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
    Complex.normSq_conj, Pi.single_apply, Complex.star_def] using h

lemma saturated_row_projection {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℂ)
    (hB : Bᴴ * B = 1) (i : Fin n) (hi : ∑ a, Complex.normSq (B i a) = 1) :
    ∀ j, (B * Bᴴ) j i = if j = i then 1 else 0 := by
  have hnorm : cNorm (Bᴴ.mulVec (Pi.single i 1)) = 1 := by
    simpa [cNorm, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
      Complex.normSq_conj, Complex.star_def] using hi
  have hz : Pi.single i 1 - B.mulVec (Bᴴ.mulVec (Pi.single i 1)) = 0 := by
    apply (cNorm_eq_zero _).mp
    rw [cNorm_projection_residual B hB, hnorm]
    simp [cNorm, Pi.single_apply]
  have he := sub_eq_zero.mp hz
  rw [Matrix.mulVec_mulVec] at he
  intro j
  have hh := congrFun he j
  simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.single_apply, eq_comm] using hh.symm

end CyclicPoint.Layer8
