/- SPDX-License-Identifier: Apache-2.0 -/
import CyclicPoint.Layer5.BlockAlgebra
noncomputable section
open scoped BigOperators
open Matrix CyclicPoint.Layer3
namespace CyclicPoint.Layer5
variable {n q k : ℕ}

lemma blockSum_const (D : OrderedBlocks n q) (c : Fin q → ℝ) (a : Fin q) :
    blockSum D (fun j => c (D.block j)) a = (blockSize D a : ℝ) * c a := by
  unfold blockSum
  calc
    _ = ∑ _j ∈ Finset.univ.filter (fun j => D.block j = a), c a := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg c (Finset.mem_filter.mp hj).2
    _ = _ := by simp [blockSize]

lemma unreduce_collision (D : OrderedBlocks n q) (Z : Matrix (Fin k) (Fin q) ℝ) :
    unreduce D Z = collisionMatrix D Z (fun j => (blockWeights D (D.block j))⁻¹) := by
  ext i j
  simp [unreduce, collisionMatrix, div_eq_mul_inv, mul_comm]

theorem unreduce_part (D : OrderedBlocks n q) (Z : Matrix (Fin k) (Fin q) ℝ) :
    part (unreduce D Z) = weightedPart (blockWeights D) Z := by
  have hs : blockSum D (fun j => (blockWeights D (D.block j))⁻¹) = blockWeights D := by
    ext a
    rw [blockSum_const D (fun a => (blockWeights D a)⁻¹) a]
    have hh : (blockWeights D a)^2 = (blockSize D a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hh, pow_two, mul_assoc, mul_inv_cancel₀ (blockWeights_pos D a).ne', mul_one]
  have hg : blockSum D (fun j => ((blockWeights D (D.block j))⁻¹)^2) = fun _ => 1 := by
    ext a
    rw [blockSum_const D (fun a => ((blockWeights D a)⁻¹)^2) a]
    have hh : (blockWeights D a)^2 = (blockSize D a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hh, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (blockWeights_pos D a).ne')]
  rw [unreduce_collision, part_collision, hs, hg]
  simp only [Matrix.diagonal_one, Matrix.mul_one, weightedPart]

lemma blockWeights_normSq (D : OrderedBlocks n q) : Layer1.normSq (blockWeights D) = (n : ℝ) := by
  unfold Layer1.normSq
  have hs (a : Fin q) : blockWeights D a * blockWeights D a = (blockSize D a : ℝ) := by
    rw [← pow_two]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  simp_rw [hs]
  have hc : ∑ a, blockSize D a = n := by
    symm
    simpa [blockSize] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin q))) (f := D.block) (by simp))
  exact_mod_cast hc

end CyclicPoint.Layer5
