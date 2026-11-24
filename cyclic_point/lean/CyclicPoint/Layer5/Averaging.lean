/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.Gauge
import CyclicPoint.Layer5.Adapter
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma blockSum_pos (D : OrderedBlocks n q) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) (a : Fin q) :
    0 < blockSum D w a := by
  apply Finset.sum_pos (fun j _ => hw j)
  exact Finset.card_pos.mp (blockSize_pos D a)

lemma mean_block (D : OrderedBlocks n q) (w : Fin n → ℝ) (j : Fin n) :
    blockMean D w j = blockSum D w (D.block j) / (blockSize D (D.block j) : ℝ) := rfl

lemma blockSum_mean (D : OrderedBlocks n q) (w : Fin n → ℝ) :
    blockSum D (blockMean D w) = blockSum D w := by
  funext a
  change blockSum D (fun j => (fun a => blockSum D w a / (blockSize D a : ℝ)) (D.block j)) a = _
  rw [blockSum_const D (fun a => blockSum D w a / (blockSize D a : ℝ)) a]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (blockSize_pos D a).ne')

lemma mean_squares (D : OrderedBlocks n q) (w : Fin n → ℝ) (a : Fin q) :
    blockSum D (fun j => blockMean D w j ^ 2) a = (blockSum D w a)^2 / (blockSize D a : ℝ) := by
  change blockSum D (fun j => (fun a => (blockSum D w a / (blockSize D a : ℝ))^2) (D.block j)) a = _
  rw [blockSum_const D (fun a => (blockSum D w a / (blockSize D a : ℝ))^2) a]
  have hn : (blockSize D a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockSize_pos D a).ne'
  field_simp

lemma mean_squares_le (D : OrderedBlocks n q) (w : Fin n → ℝ) (a : Fin q) :
    blockSum D (fun j => blockMean D w j ^ 2) a ≤ blockSum D (fun j => w j ^ 2) a := by
  let F := Finset.univ.filter (fun j => D.block j = a)
  have hF : F.Nonempty := Finset.card_pos.mp (blockSize_pos D a)
  have hv := (PG.varianceIdentity F w hF).1
  have hn : 0 ≤ ∑ j ∈ F, (w j - PG.mean F w)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rw [hv] at hn
  rw [mean_squares]
  exact sub_nonneg.mp hn

lemma mean_squares_eq_iff (D : OrderedBlocks n q) (w : Fin n → ℝ) :
    blockSum D (fun j => blockMean D w j ^ 2) = blockSum D (fun j => w j ^ 2) ↔
      ∀ i j, D.block i = D.block j → w i = w j := by
  constructor
  · intro h i j hij
    let F := Finset.univ.filter (fun t => D.block t = D.block i)
    have hF : F.Nonempty := ⟨i,by simp [F]⟩
    have hv := PG.varianceIdentity F w hF
    have he := congrFun h (D.block i)
    rw [mean_squares] at he
    have hz : (∑ t ∈ F, (w t - PG.mean F w)^2) = 0 := by
      rw [hv.1]
      exact sub_eq_zero.mpr he.symm
    obtain ⟨c,hc⟩ := hv.2.mp hz
    exact (hc i (by simp [F])).trans (hc j (by simp [F,hij])).symm
  · intro h
    have he : blockMean D w = w := by
      funext j
      change PG.mean (Finset.univ.filter (fun i => D.block i = D.block j)) w = w j
      apply PG.mean_of_constant _ _ ⟨j,by simp⟩
      intro i hi
      exact h i j (Finset.mem_filter.mp hi).2
    rw [he]

lemma diagonal_gram_det (Y : Matrix (Fin k) (Fin q) ℝ) (u : Fin q → ℝ) :
    (Y * Matrix.diagonal u * Y.transpose).det =
      ∑ J : Bases q k, coefficient u J * plucker Y J ^ 2 := by
  rw [cauchyBinet_bases]
  apply Finset.sum_congr rfl
  intro J _
  have he : (Y * Matrix.diagonal u).submatrix id (TP.index J) =
      Y.submatrix id (TP.index J) * Matrix.diagonal (u ∘ TP.index J) := by
    ext i j; simp [Matrix.mul_diagonal]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Layer4.coefficient_eq_prod]
  have ht : (Y.transpose.submatrix (TP.index J) id).det = plucker Y J := Matrix.det_transpose _
  rw [ht]
  simp only [plucker, Function.comp_apply]
  ring

lemma coefficient_pos (u : Fin q → ℝ) (hu : ∀ a, 0 < u a) (J : Bases q k) : 0 < coefficient u J :=
  Finset.prod_pos (fun a _ => hu a)

lemma diagonal_gram_pos (Y : Matrix (Fin k) (Fin q) ℝ) (hY : PositiveMaximal Y) (hkq : k ≤ q)
    (u : Fin q → ℝ) (hu : ∀ a, 0 < u a) : 0 < (Y * Matrix.diagonal u * Y.transpose).det := by
  letI := Layer2.bases_nonempty hkq
  rw [diagonal_gram_det]
  apply Finset.sum_pos (fun J _ => mul_pos (coefficient_pos u hu J) (sq_pos_of_pos (hY J)))
  exact Finset.univ_nonempty

lemma diagonal_gram_mono (Y : Matrix (Fin k) (Fin q) ℝ) (u v : Fin q → ℝ)
    (hu : ∀ a, 0 < u a) (huv : ∀ a, u a ≤ v a) :
    (Y * Matrix.diagonal u * Y.transpose).det ≤ (Y * Matrix.diagonal v * Y.transpose).det := by
  rw [diagonal_gram_det, diagonal_gram_det]
  apply Finset.sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Finset.prod_le_prod (fun a _ => (hu a).le) (fun a _ => huv a)

lemma diagonal_gram_strict (Y : Matrix (Fin k) (Fin q) ℝ) (hY : PositiveMaximal Y)
    (hk : 1 ≤ k) (hkq : k ≤ q) (u v : Fin q → ℝ)
    (hu : ∀ a, 0 < u a) (huv : ∀ a, u a ≤ v a) (hne : u ≠ v) :
    (Y * Matrix.diagonal u * Y.transpose).det < (Y * Matrix.diagonal v * Y.transpose).det := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  obtain ⟨J,hJ⟩ := basis_containing hk hkq a
  rw [diagonal_gram_det, diagonal_gram_det]
  apply Finset.sum_lt_sum
  · intro I _
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun a _ => (hu a).le) (fun a _ => huv a)) (sq_nonneg _)
  · refine ⟨J,Finset.mem_univ _,?_⟩
    apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos (hY J))
    exact Finset.prod_lt_prod (fun a _ => hu a) (fun a _ => huv a) ⟨a,hJ,lt_of_le_of_ne (huv a) ha⟩

theorem blockAveraging (D : OrderedBlocks n q) (hk : 1 ≤ k) (hkq : k ≤ q)
    (Y : Matrix (Fin k) (Fin q) ℝ) (hY : PositiveMaximal Y) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j) :
    CollisionCell D (collisionMatrix D Y (blockMean D w)) ∧
    part (collisionMatrix D Y w) ≤ part (collisionMatrix D Y (blockMean D w)) ∧
    (part (collisionMatrix D Y w) = part (collisionMatrix D Y (blockMean D w)) ↔
      ∀ i j, D.block i = D.block j → w i = w j) := by
  have hm := blockMean_pos D w hw
  refine ⟨collisionMatrix_cell D Y hY _ hm, ?_⟩
  let u := blockSum D (fun j => blockMean D w j ^ 2)
  let v := blockSum D (fun j => w j ^ 2)
  have hu : ∀ a, 0 < u a := blockSum_pos D _ (fun j => sq_pos_of_pos (hm j))
  have hv : ∀ a, 0 < v a := blockSum_pos D _ (fun j => sq_pos_of_pos (hw j))
  have huv : ∀ a, u a ≤ v a := mean_squares_le D w
  have hdu := diagonal_gram_pos Y hY hkq u hu
  have hdv := diagonal_gram_pos Y hY hkq v hv
  have hden := diagonal_gram_mono Y u v hu huv
  let N := (∑ J : Bases q k, coefficient (blockSum D w) J * plucker Y J)^2
  have hn : 0 < N := by
    letI := Layer2.bases_nonempty hkq
    apply sq_pos_of_pos
    exact Finset.sum_pos (fun J _ => mul_pos (coefficient_pos _ (blockSum_pos D w hw) J) (hY J)) Finset.univ_nonempty
  rw [part_collision, part_collision, blockSum_mean]
  change N / _ ≤ N / _ ∧ (N / _ = N / _ ↔ _)
  constructor
  · exact div_le_div_of_nonneg_left hn.le hdu hden
  · have hiff : N / (Y * Matrix.diagonal v * Y.transpose).det = N / (Y * Matrix.diagonal u * Y.transpose).det ↔
        (Y * Matrix.diagonal v * Y.transpose).det = (Y * Matrix.diagonal u * Y.transpose).det := by
      constructor
      · intro he
        exact (mul_left_cancel₀ hn.ne' ((div_eq_div_iff hdv.ne' hdu.ne').mp he)).symm
      · intro he; rw [he]
    rw [hiff]
    constructor
    · intro he
      apply (mean_squares_eq_iff D w).mp
      by_contra hne
      exact (ne_of_lt (diagonal_gram_strict Y hY hk hkq u v hu huv hne)) he.symm
    · intro he
      have he' := (mean_squares_eq_iff D w).mpr he
      change (Y * Matrix.diagonal v * Y.transpose).det = (Y * Matrix.diagonal u * Y.transpose).det
      rw [show u = v from he']
end CyclicPoint.Layer5
