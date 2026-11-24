/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.RowSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma gram_pos (Z : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) :
    0 < (Z * Z.transpose).det := by
  have h : Function.Injective Z.vecMul := hZ
  simpa using (Matrix.PosDef.mul_conjTranspose_self Z h).det_pos

lemma gram_plucker (Z : Matrix (Fin k) (Fin q) ℝ) :
    (Z * Z.transpose).det = ∑ I : Bases q k, plucker Z I ^ 2 := by
  rw [cauchyBinet_bases]
  apply Finset.sum_congr rfl
  intro I _
  change plucker Z I * (Z.submatrix id (TP.index I)).transpose.det = _
  rw [Matrix.det_transpose, pow_two]
  rfl

lemma exists_plucker_ne_zero (Z : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) :
    ∃ I, plucker Z I ≠ 0 := by
  by_contra! h
  have hp := gram_pos Z hZ
  rw [gram_plucker] at hp
  simp [h] at hp

lemma fullRank_of_minor (Z : Matrix (Fin k) (Fin q) ℝ) (f : Fin k → Fin q)
    (hf : (Z.submatrix id f).det ≠ 0) : FullRowRank Z := by
  intro u v huv
  apply Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf))
  ext j
  exact congrFun huv (f j)

lemma positive_fullRank (Z : Matrix (Fin k) (Fin q) ℝ) (hkq : k ≤ q) (hZ : PositiveMaximal Z) :
    FullRowRank Z := by
  letI := Layer2.bases_nonempty hkq
  let I : Bases q k := Classical.arbitrary _
  exact fullRank_of_minor Z (TP.index I) (hZ I).ne'

lemma plucker_tuple (Z W : Matrix (Fin k) (Fin q) ℝ) (c : ℝ)
    (h : ∀ I, plucker Z I = c * plucker W I) (f : Fin k → Fin q) :
    (Z.submatrix id f).det = c * (W.submatrix id f).det := by
  classical
  let B : Matrix (Fin q) (Fin k) ℝ := Matrix.of (fun j a => if j = f a then 1 else 0)
  have he (A : Matrix (Fin k) (Fin q) ℝ) : A * B = A.submatrix id f := by
    ext i a
    simp only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    simp
  rw [← he Z, ← he W, cauchyBinet_bases, cauchyBinet_bases, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  change plucker Z I * _ = c * (plucker W I * _)
  rw [h I, mul_assoc]

lemma chart_entry (Z : Matrix (Fin k) (Fin q) ℝ) (f : Fin k → Fin q)
    (hf : (Z.submatrix id f).det ≠ 0) (i : Fin k) (j : Fin q) :
    (Z.submatrix id f).det * ((Z.submatrix id f)⁻¹ * Z) i j =
      (Z.submatrix id (Function.update f i j)).det := by
  classical
  have h := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (Z.submatrix id f)
    (fun a => Z a j) (isUnit_iff_ne_zero.mpr hf)) i
  rw [Matrix.cramer_apply] at h
  have he : (Z.submatrix id f).updateCol i (fun a => Z a j) =
      Z.submatrix id (Function.update f i j) := by
    ext a b
    by_cases hb : b = i <;> simp [Matrix.updateCol, hb]
  simpa only [he, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

theorem samePlane_of_plucker (Z W : Matrix (Fin k) (Fin q) ℝ) (hZ : FullRowRank Z) (hW : FullRowRank W)
    (c : ℝ) (hc : c ≠ 0) (h : ∀ I, plucker Z I = c * plucker W I) : SamePlane Z W := by
  obtain ⟨I,hI⟩ := exists_plucker_ne_zero W hW
  have hz : plucker Z I ≠ 0 := by rw [h I]; exact mul_ne_zero hc hI
  let A := Z.submatrix id (TP.index I)
  let B := W.submatrix id (TP.index I)
  have hn : A⁻¹ * Z = B⁻¹ * W := by
    ext i j
    have h1 := chart_entry Z (TP.index I) hz i j
    have h2 := chart_entry W (TP.index I) hI i j
    have ht := plucker_tuple Z W c h (Function.update (TP.index I) i j)
    have hd : A.det = c * B.det := h I
    change A.det * (A⁻¹ * Z) i j = _ at h1
    change B.det * (B⁻¹ * W) i j = _ at h2
    apply mul_left_cancel₀ hz
    calc
      A.det * (A⁻¹ * Z) i j = _ := h1
      _ = c * (W.submatrix id (Function.update (TP.index I) i j)).det := ht
      _ = A.det * (B⁻¹ * W) i j := by rw [← h2, hd, mul_assoc]
  have h1 := samePlane_rowChange Z A⁻¹ (by simpa [A, plucker] using inv_ne_zero hz)
  have h2 := samePlane_rowChange W B⁻¹ (by simpa [B, plucker] using inv_ne_zero hI)
  exact h1.symm.trans (hn ▸ h2)

end CyclicPoint.Layer5
